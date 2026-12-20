import DoubleSix.ReducedSound
import DoubleSix.Tail

/-! Mixed finite play trees in the reduced game. The three outcomes are
shifted signed payoff, probability still active, and expected turns up
to this horizon. A player is constrained only when designated. -/
namespace DoubleSix.Reduced
open Filter Topology

theorem dice : rolls.length = 4 ∧ rolls.Nodup ∧
    rolls = [1,2].flatMap (fun d => [1,2].map (d,·)) := by decide +kernel

noncomputable def avg (f : Roll → ℝ) := (f (1,1)+f (1,2)+f (2,1)+f (2,2))/4

theorem mean_le (a b : Roll → ℝ) (h : ∀ d ∈ rolls, a d ≤ b d) : avg a ≤ avg b := by
  unfold avg
  linarith [h (1,1) (by decide),h (1,2) (by decide),h (2,1) (by decide),h (2,2) (by decide)]

theorem mean_nat (f : Roll → Nat) :
    avg (fun d => (f d : ℝ)) = ((rolls.map f).sum:ℝ)/4 := by
  simp [rolls,avg]
  ring

def flip (p : Option Bool) := p.map (!·)

inductive Run (h : Nat) (t : Data) (s : Bool) :
    Option Bool → Nat → Board → ℝ → ℝ → ℝ → Prop
  | endGame (p n b) (e : terminal b) : Run h t s p n b (child h t s b) 0 0
  | cutoff (p b) (live : legal h b) : Run h t s p 0 b (3*(t.scale s:ℝ)) 1 0
  | move {n b p} (live : legal h b) (a : Roll → Board) (f d k : Roll → ℝ)
      (ok : ∀ r ∈ rolls, Turn h b r (a r) ∧
        (p = some true → child h t s (a r) = best h t s b r))
      (go : ∀ r ∈ rolls, Run h t s (flip p) n (a r) (f r) (d r) (k r)) :
      Run h t s p (n+1) b (6*(t.scale s:ℝ)-avg f) (avg d) (1+avg k)
  | mix {n b p x y u v g f} (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
      (l : Run h t s p n b x u g) (r : Run h t s p n b y v f) :
      Run h t s p n b (q*x+(1-q)*y) (q*u+(1-q)*v) (q*g+(1-q)*f)

variable {h n : Nat} {t : Data} {s : Bool} {b : Board} {p : Option Bool} {x u k : ℝ}
  (cert : certificate h t)

theorem not_end (l : legal h b) : ¬terminal b := Nat.ne_of_gt l.2.1.2.1

include cert in
theorem time_bound (live : legal h b) :
    1+avg (fun d => (longest h t b d:ℝ)) ≤ (t.weight b : ℝ) := by
  have w := Nat.cast_le (α:=ℝ) |>.mpr (checked cert live).2.2.2.2
  rw [mean_nat]
  push_cast at w ⊢
  linarith

private theorem mix_bound {q a b z : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1)
    (u : a ≤ z) (v : b ≤ z) : q*a+(1-q)*b ≤ z := by
  linarith [mul_le_mul_of_nonneg_left u lo,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hi)]

include cert in
theorem stopping (g : Run h t s p n b x u k) :
    0 ≤ u ∧ u ≤ 1 ∧ n*u ≤ k ∧ k ≤ time t b := by
  induction g with
  | endGame p n b e => simp [time,e]
  | cutoff p b _ => simp
  | @move n b p live a f d k ok _ ih =>
    have nonneg := mean_le (fun _ => 0) d (fun r hr => (ih r hr).1)
    have small := mean_le d (fun _ => 1) (fun r hr => (ih r hr).2.1)
    have markov := mean_le (fun r => n*d r) k (fun r hr => (ih r hr).2.2.1)
    have cost := mean_le k (fun r => (longest h t b r:ℝ)) (fun r hr => by
      apply (ih r hr).2.2.2.trans
      exact Nat.cast_le.mpr (below (List.mem_map.mpr
        ⟨_,(endpoints_iff _ _ _ _).mpr (ok r hr).1,rfl⟩)))
    have lo : 0 ≤ avg d := by simpa [avg] using nonneg
    have hi : avg d ≤ 1 := by norm_num [avg] at small; exact small
    have eq : avg (fun r => n*d r) = n*avg d := by unfold avg; ring
    rw [eq] at markov
    rw [time,if_neg (not_end live)]
    refine ⟨lo,hi,?_,(add_le_add le_rfl cost).trans (time_bound cert live)⟩
    push_cast
    linarith
  | mix q lo hi _ _ l r =>
    have e := sub_nonneg.mpr hi
    refine ⟨add_nonneg (mul_nonneg lo l.1) (mul_nonneg e r.1),
      mix_bound lo hi l.2.1 r.2.1,?_,mix_bound lo hi l.2.2.2 r.2.2.2⟩
    linarith [mul_le_mul_of_nonneg_left l.2.2.1 lo,mul_le_mul_of_nonneg_left r.2.2.1 e]

include cert in
theorem almost_sure (f d k : Nat → ℝ)
    (g : ∀ n, Run h t s p n b (f n) (d n) (k n)) :
    Tendsto d atTop (𝓝 0) := by
  have lim : Tendsto (fun n : Nat => (time t b:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => (stopping cert (g n)).1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm]
  exact (stopping cert (g n)).2.2.1.trans (stopping cert (g n)).2.2.2

#print axioms stopping
#print axioms almost_sure
end DoubleSix.Reduced
