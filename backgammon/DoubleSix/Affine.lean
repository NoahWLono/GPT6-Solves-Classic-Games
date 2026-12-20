import DoubleSix.Post

/-! On a closed single-scoring region with the cube disabled for both
players, continuation awards transform the whole value function affinely. -/
namespace DoubleSix.Late
open DoubleSix.Arena DoubleSix.Full DoubleSix.Rules DoubleSix.Transport
open DoubleSix.Bear (rolls mass)
open Filter Topology Function

variable {C D : Type} {r : Terms C} {t : Terms D}

theorem transform {x : State C → ℝ} {y : State D → ℝ}
    {a b : ℝ} (pos : 0 ≤ a) {v : Position} (h : Off v.val)
    (p : Bool) (c : C) (d : D)
    (win : ∀ z, Off z → r.win p c z.2 = a * t.win p d z.2 + b)
    (cont : ∀ u : Position, Off u.val → x (u,!p,c) = a * y (u,!p,d) + b) :
    roll r x v p c = a * roll t y v p d + b := by
  let s : State C := (v,p,c)
  let w : State D := (v,p,d)
  let X (z : Roll) := fold (pay _ x) (choices r s c z)
  let Y (z : Roll) := fold (pay _ y) (choices t w d z)
  have leaf (z : Roll) (m : Plays s z) :
      pay _ x (next r s c z m) = a * pay _ y (next t w d z m) + b := by
    have off := off_turn h (tr:=m.val.1) (z:=m.val.2) m.property
    by_cases done : finished m.val.2.swap
    · simp only [next,dif_pos done,pay,Sum.elim_inl,id]
      exact win _ off
    · simp only [next,dif_neg done,pay,Sum.elim_inr]
      exact cont _ ⟨off.2,off.1⟩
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
    (win : ∀ p z, Off z → r.win p c z.2 = a * t.win p d z.2 + b)
    (v : Position) (h : Off v.val) (p : Bool) :
    value _ (game r) (v,p,c) = a * value _ (game t) (v,p,d) + b := by
  let f := T _ (game r)
  let g := T _ (game t)
  have steps (n : ℕ) (z : Position) (hz : Off z.val) (q : Bool) :
      f^[n] (fun _ => b) (z,q,c) = a * g^[n] 0 (z,q,d) + b := by
    induction n generalizing z q with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      unfold f g
      rw [formula,formula,disabled,disabled',if_neg (by decide),if_neg (by decide)]
      exact transform pos hz q c d (win q) (fun u hu => ih u hu _)
  have x := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game r))
    (fun _ => b)) (v,p,c)
  have y := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game t)) 0) (v,p,d)
  apply tendsto_nhds_unique x
  apply Tendsto.congr _ ((y.const_mul a).add_const b)
  intro n
  simpa only [f,g,iterate_mul] using (steps (1380*n) v h p).symm

#print axioms no_cube
end DoubleSix.Late
