import DoubleSix.PostOffer

/-! When the leader has borne off, a trailer win is a single. A leader
win ends the match regardless of its multiplicity. The dead-cube value is a
linear function of cubeless win probability, even for contact positions. -/
namespace DoubleSix.Leader
open DoubleSix.Dead (single)
open DoubleSix.Arena DoubleSix.Full DoubleSix.Rules DoubleSix.Transport
open DoubleSix.Bear (rolls mass)
open Filter Topology Function

variable {C D : Type} {r : Terms C} {t : Terms D}

theorem transform {x : State C → ℝ} {y : State D → ℝ}
    {a b : ℝ} (pos : 0 ≤ a) {v : Position} (p : Bool) (h : single p v.val) (c : C) (d : D)
    (win : ∀ z, single p z → r.win p c z.2 = a * t.win p d z.2 + b)
    (cont : ∀ u : Position, single (!p) u.val → x (u,!p,c) = a * y (u,!p,d) + b) :
    roll r x v p c = a * roll t y v p d + b := by
  let s : State C := (v,p,c)
  let w : State D := (v,p,d)
  let X (z : Roll) := fold (pay _ x) (choices r s c z)
  let Y (z : Roll) := fold (pay _ y) (choices t w d z)
  have leaf (z : Roll) (m : Plays s z) :
      pay _ x (next r s c z m) = a * pay _ y (next t w d z m) + b := by
    have off := Dead.turn h m.property
    by_cases done : finished m.val.2.swap
    · simp only [next,dif_pos done,pay,Sum.elim_inl,id]
      exact win _ off.1
    · simp only [next,dif_neg done,pay,Sum.elim_inr]
      exact cont _ off.2
  have eq (z : Roll) : X z = a * Y z + b := by
    obtain ⟨⟨m,em⟩,mx⟩ := all_actions r s c z (pay _ x)
    obtain ⟨⟨n,en⟩,ny⟩ := all_actions t w d z (pay _ y)
    have l := mx n
    have u := ny m
    rw [leaf z n,← en] at l
    have e : X z = a * pay _ y (next t w d z m) + b := em.trans (leaf z m)
    change if p then X z ≤ a * Y z + b else a * Y z + b ≤ X z at l
    change if p then Y z ≤ _ else _ ≤ Y z at u
    by_cases hp : p = true
    · rw [if_pos hp] at l u
      exact le_antisymm l ((add_le_add_right (mul_le_mul_of_nonneg_left u pos) b).trans e.ge)
    · rw [if_neg hp] at l u
      exact le_antisymm (e.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left u pos) b)) l
  have sum (l : List Roll) :
      (l.map X).sum = a * (l.map Y).sum + l.length * b := by
    induction l with
    | nil => simp
    | cons z l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
        List.length_cons,eq,ih]; push_cast; ring
  change (rolls.map X).sum / 36 = a * ((rolls.map Y).sum / 36) + b
  rw [sum,mass.1]
  push_cast
  ring

theorem no_cube [Fintype C] [Fintype D] {a b : ℝ} (pos : 0 ≤ a) (c : C) (d : D)
    (disabled : ∀ p, r.canOffer p c = false) (disabled' : ∀ p, t.canOffer p d = false)
    (win : ∀ p z, single p z → r.win p c z.2 = a * t.win p d z.2 + b)
    (v : Position) (p : Bool) (h : single p v.val) :
    value _ (game r) (v,p,c) = a * value _ (game t) (v,p,d) + b := by
  let f := T _ (game r)
  let g := T _ (game t)
  have steps (n : ℕ) (z : Position) (q : Bool) (hz : single q z.val) :
      f^[n] (fun _ => b) (z,q,c) = a * g^[n] 0 (z,q,d) + b := by
    induction n generalizing z q with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      unfold f g
      rw [formula,formula,disabled,disabled',if_neg (by decide),if_neg (by decide)]
      exact transform pos q hz c d (win q) (fun u hu => ih u _ hu)
  have x := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game r))
    (fun _ => b)) (v,p,c)
  have y := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game t)) 0) (v,p,d)
  apply tendsto_nhds_unique x
  apply Tendsto.congr _ ((y.const_mul a).add_const b)
  intro n
  simpa only [f,g,iterate_mul] using (steps (1260*n) v p h).symm


open DoubleSix.Boundary

noncomputable def winChance (b : Position) (p : Bool) :=
  probability.eval (Scores.signed b p)

theorem live_value {C : Type} [Fintype C] (r : Terms C) (c : C)
    (disabled : ∀ p, r.canOffer p c = false) {w : ℝ} (pos : 0 ≤ w)
    (award : ∀ p z, single p z → probability.eval (r.win p c z.2) = if p then 0 else w)
    (v : Position) (p : Bool) (h : single p v.val) :
    probability.eval (value _ (game r) (v,p,c)) = w * winChance v p := by
  have paid (t : Bool) (z : Board) (ok : single t z) :
      r.win t c z.2 = w * Scores.only.win t () z.2 + (w-1) := by
    have e := award _ _ ok
    rw [chance] at e
    cases t <;> simp [Scores.only,sign] at * <;> linarith
  have e := no_cube (r:=r) (t:=Scores.only) pos c () disabled (fun _ => rfl) paid v p h
  rw [e,winChance,Scores.signed,chance,chance]
  ring

variable {k n : ℕ}

theorem paid_price (pos : 0 < k) (n : ℕ) (v : Position) (p : Bool) (h : single p v.val) :
    board k n true v p (Post.paid pos) = P k (n-2) * winChance v p := by
  apply live_value (system k n true) _ (no_redouble pos n) ((sequence pos).positive _).le _ v p h
  intro t z hz
  rw [win_paid]
  cases t
  · change 0 ∈ z.2 at hz
    rw [Cube.ordinary,if_pos hz]
  · rfl

theorem crawford_price (pos : 0 < k) (n : ℕ) (v : Position) (p : Bool) (h : single p v.val) :
    board k n false v p none = P k (n-1) * winChance v p := by
  have disabled (t : Bool) : (system k n false).canOffer t none = false := by
    simp [system,matchLayer,layer,score,Cube.crawford]
  apply live_value (system k n false) _ disabled ((sequence pos).positive _).le _ v p h
  intro t z hz
  rw [win_center]
  cases t
  · change 0 ∈ z.2 at hz
    rw [Cube.ordinary,if_pos hz]
  · rfl

theorem post_price (pos : 0 < k) (h : 1 < n) (b : Position) (off : 0 ∈ b.val.2) :
    board k n true b false none =
    min (P k (n-1)) (P k (n-2) * winChance b false) := by
  rw [offer_after_off pos h b off,paid_price pos n b false off]

theorem threshold (pos : 0 < k) (h : 1 < n) :
    1/2 ≤ P k (n-1) / P k (n-2) ∧ P k (n-1) / P k (n-2) ≤ 1 := by
  have s := sequence pos
  have p := s.positive (n-2)
  rw [le_div_iff₀ p,div_le_iff₀ p,one_mul,mul_comm]
  exact ⟨by simpa only [show n-2+1=n-1 by omega] using s.half (n-2) p.le,
    s.decreases (by omega)⟩

theorem reply (pos : 0 < k) (n : ℕ) (b : Position) (off : 0 ∈ b.val.2) :
    board k n true b false (Post.paid pos) ≤ P k (n-1) ↔
    winChance b false ≤ P k (n-1) / P k (n-2) := by
  rw [paid_price pos n b false off,le_div_iff₀' ((sequence pos).positive _)]

#print axioms post_price
#print axioms crawford_price
#print axioms threshold
#print axioms reply
end DoubleSix.Leader
