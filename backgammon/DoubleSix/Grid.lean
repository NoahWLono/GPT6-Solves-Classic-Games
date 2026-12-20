import DoubleSix.RaceEval

/-! From one-step rounding to exact actions in separated games.
The residual hypothesis is local and all utilities use the same units. -/
namespace DoubleSix.Rules.Race
open DoubleSix.Arena
open DoubleSix.Bear (rolls mass)

variable {S : Type} (G : Layout S) (g : Game G)
variable (R : Board → Prop)
variable (closed : ∀ b r c, Valid 15 b → R b → r ∈ rolls →
  c ∈ moves b r.1 r.2 → R c.2.swap)

include closed in
theorem local_step {s : S} {u v : S → ℝ} {m : ℝ}
    (a : apart (G.board s)) (q : R (G.board s)) (pos : 0 ≤ m)
    (err : ∀ t, apart (G.board t) → R (G.board t) →
      horizon (G.board t) < horizon (G.board s) → |u t-v t| ≤ m) :
    |T G g u s - T G g v s| ≤ m := by
  obtain ⟨p,h⟩ := witness (post G u) (post G v) (g s)
  apply h.trans
  rcases p with z|policy
  · simpa [post]
  let f (r : Roll) := fold (pay G u) (policy r)
  let j (r : Roll) := fold (pay G v) (policy r)
  have bound : ∀ r ∈ rolls, |f r-j r| ≤ m * (1:ℝ) := by
    intro r hr
    rw [mul_one]
    obtain ⟨l,w⟩ := witness (pay G u) (pay G v) (policy r)
    apply w.trans
    unfold pay
    cases eq : l.target with
    | inl z => simpa
    | inr t =>
      have ok := l.legal hr
      have dice := pips r hr
      have b := G.live s
      have step := decreases (G.valid s) a
        (Classical.byContradiction (fun no => b (.inl no)))
        (Classical.byContradiction (fun no => b (.inr no))) dice.1 dice.2 ok
      have next := closed _ r l.play (G.valid s) q hr ok
      rw [← l.follows t eq] at step next
      exact err t step.2 next step.1
  change |(rolls.map f).sum/36 - (rolls.map j).sum/36| ≤ m
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<36),
    div_le_iff₀ (by norm_num : (0:ℝ)<36)]
  have w := sum_gap f j (fun _ => 1) rolls m bound
  rw [constant_sum,mass.1,mul_one] at w
  simpa using w

include closed in
theorem rounding [Fintype S] (v : S → ℝ) {ε : ℝ} (pos : 0 ≤ ε)
    (residual : ∀ s, apart (G.board s) → R (G.board s) → |v s-T G g v s| ≤ ε)
    (s : S) (a : apart (G.board s)) (q : R (G.board s)) :
    |v s-value G g s| ≤ (horizon (G.board s):ℝ)*ε := by
  induction s using WellFounded.induction (_root_.measure (fun s => horizon (G.board s))).wf with
  | h s ih =>
    have b := G.live s
    have x := live_turns (Classical.byContradiction (fun no => b (.inl no)))
    have y := live_turns (Classical.byContradiction (fun no => b (.inr no)))
    have one : 1 ≤ horizon (G.board s) := by unfold horizon; omega
    have nonneg : 0 ≤ (horizon (G.board s):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast one)
    have step : |T G g v s-T G g (value G g) s| ≤ ((horizon (G.board s):ℝ)-1)*ε := by
      apply local_step G g R closed a q (mul_nonneg nonneg pos)
      intro t sep r le
      apply (ih t le sep r).trans
      apply mul_le_mul_of_nonneg_right _ pos
      rw [le_sub_iff_add_le]
      exact_mod_cast Nat.succ_le_of_lt le
    rw [equation] at step
    exact (abs_sub_le _ _ _).trans ((add_le_add (residual s a q) step).trans (by linarith))

def atHome (b : Board) := (∀ p ∈ b.1, p ≤ 6) ∧ (∀ p ∈ b.2, p ≤ 6)

theorem home_sep {b : Board} (q : atHome b) : apart b := by
  intro p hp w hw
  have := q.1 p hp
  have := q.2 w hw
  omega

theorem home_stays : ∀ b r c, Valid 15 b → atHome b → r ∈ rolls →
    c ∈ moves b r.1 r.2 → atHome c.2.swap := by
  intro b r c _ q _ m
  obtain ⟨_,_,h⟩ := ((moves_iff _ _ _ _).mp m).1
  suffices aux : ∀ {z b tr ds}, Prefix b ds tr z → atHome b → atHome z by
    exact ⟨(aux h q).2,(aux h q).1⟩
  intro z b tr ds p
  induction p with
  | nil => exact id
  | @more b d k ds tr z move _ ih =>
    intro h
    apply ih
    rw [no_hit (home_sep h) move]
    refine ⟨?_,h.2⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · have := h.1 k move.2.2.1; omega
    · exact h.1 w (List.mem_of_mem_erase m)

theorem home_rounding [Fintype S] (v : S → ℝ) {ε : ℝ} (pos : 0 ≤ ε)
    (residual : ∀ s, atHome (G.board s) → |v s-T G g v s| ≤ ε)
    (s : S) (q : atHome (G.board s)) :
    |v s-value G g s| ≤ 65*ε := by
  apply (rounding G g atHome home_stays v pos (fun s _ h => residual s h)
    s (home_sep q) q).trans
  have lim := turns_home q.1 (G.valid s).1.le
  have h : horizon (G.board s) ≤ 65 := by unfold horizon; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos

#print axioms home_rounding

/-- Leading digits as integer inequalities. We use a real radix so that
the same proof works with different projections and grids. -/
def initialDigits (r : ℝ) (x : ℝ) (n : ℕ) : Prop := n ≤ r*x ∧ r*x < (n:ℝ)+1

theorem best_stable {r x y q x' y' : ℝ} {i j g : ℕ}
    (rp : 0 < r) (qp : 0 < q) (budget : 65*r ≤ ((g:ℝ)-1)*q)
    (a : initialDigits r x i) (b : initialDigits r y j)
    (gap : x=y ∨ i+g ≤ j)
    (e : |x'-x| ≤ 65*(1/(2*q))) (f : |y'-y| ≤ 65*(1/(2*q)))
    (picked : y' ≤ x') : y=x := by
  rcases gap with t|h
  · exact t.symm
  have diff : (i:ℝ)+(g:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
  have sep : (g:ℝ)-1 < r*(y-x) := by linarith [a.2,b.1]
  have bound : y-x ≤ 65/q := by
    have adjust : 65*(1/(2*q)) = (65/q)/2 := by ring
    linarith [(abs_le.mp e).2,(abs_le.mp f).1]
  have big : (g:ℝ)-1 < r*(65/q) := sep.trans_le (mul_le_mul_of_nonneg_left bound rp.le)
  rw [← mul_div_assoc,lt_div_iff₀ qp] at big
  linarith

theorem baseline_budget :
    (65:ℝ)*36^11 ≤ ((5:ℝ)-1)*2^61 := by norm_num

theorem half_round {x r : ℝ} {n : ℕ} (h : initialDigits r (x+1/(2*r)) n) (pos : 0 < r) :
    |(n:ℝ)/r - x| ≤ 1/(2*r) := by
  have e := h.1
  have f := h.2
  have t : r*(1/(2*r))=1/2 := by
    rw [← mul_div_assoc,mul_comm (2:ℝ),mul_div_mul_left _ _ pos.ne']
  rw [mul_add,t] at e f
  have prod := abs_mul r ((n:ℝ)/r-x)
  rw [abs_of_pos pos] at prod
  apply le_of_mul_le_mul_left _ pos
  rw [t,← prod,
      mul_sub, mul_div_cancel₀ _ pos.ne',abs_le]
  constructor <;> linarith

#print axioms best_stable
#print axioms half_round
end DoubleSix.Rules.Race
