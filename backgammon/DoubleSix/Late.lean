import DoubleSix.Fair

/-! Positions where both sides have borne off form a closed live subgame
until termination. A local comparison principle for rolling on that set. -/
namespace DoubleSix.Late
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Transport
open DoubleSix.Bear (rolls sum_mono)

def Off (b : Board) : Prop := 0 ∈ b.1 ∧ 0 ∈ b.2

theorem off_step {b : Board} (h : Off b) {d p : ℕ} (a : Allows b d p) :
    Off (applyStep b d p) := by
  obtain ⟨hd,_,_,hp,lim,_,_⟩ := a
  have np : 0 ≠ p := by omega
  have nq : 0 ≠ 25-(p-d) := by omega
  constructor
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne np).mpr h.1)
  · simp only [applyStep]
    split
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne nq).mpr h.2)
    · exact h.2

theorem off_trace {b z ds tr} (h : Off b) (m : Prefix b ds tr z) : Off z := by
  induction m with
  | nil => exact h
  | more a _ ih => exact ih (off_step h a)

theorem off_turn {b z : Board} {d e tr} (h : Off b) (m : (tr,z) ∈ moves b d e) : Off z := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp m).1
  exact off_trace h p

theorem multiplier {b : Board} (h : Off b) (j : Bool) (c : Cube.Cube) :
    Cube.factor b.2 j c = 1 := by simp [Cube.factor,h.2]

variable {C D : Type} {r : Terms C} {t : Terms D}

theorem compare {x : State C → ℝ} {y : State D → ℝ} {b : Position} (h : Off b.val)
    (p : Bool) (c : C) (d : D)
    (win : ∀ z, Off z → r.win p c z.2 ≤ t.win p d z.2)
    (cont : ∀ a : Position, Off a.val → x (a,!p,c) ≤ y (a,!p,d)) :
    roll r x b p c ≤ roll t y b p d := by
  let s : State C := (b,p,c)
  let w : State D := (b,p,d)
  unfold roll post
  simp only [Sum.elim_inr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro z _
  refine le_trans ?_ (one_mul _).le
  apply tree_le p _ _ (next r s c z) (next t w d z) (by norm_num : (0:ℝ) ≤ 1)
  intro m
  have a := off_turn h (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases e : finished m.val.2.swap
  · simp only [next,e,dif_pos,pay,Sum.elim_inl,id,one_mul]
    exact win _ a
  · simp only [next,dif_neg e,pay,Sum.elim_inr,one_mul]
    exact cont _ ⟨a.2,a.1⟩

def nilTerms : Terms Unit where
  canOffer _ _ := false
  accepted _ _ := ()
  pass _ _ := 0
  win _ _ _ := 0

theorem nonpos {x : State C → ℝ} {b : Position} (h : Off b.val)
    (p : Bool) (c : C)
    (win : ∀ z, Off z → r.win p c z.2 ≤ 0)
    (cont : ∀ a : Position, Off a.val → x (a,!p,c) ≤ 0) :
    roll r x b p c ≤ 0 := by
  have e : roll nilTerms 0 b p () = 0 := by
    simpa only [zero_mul] using scaled nilTerms nilTerms 0 0 b p () ()
      (le_refl (0:ℝ)) (fun l => by simp [nilTerms]) (fun _ _ => by simp)
  exact le_trans (compare (t:=nilTerms) (y:=0) h p c () win cont) e.le

#print axioms off_turn
#print axioms compare
end DoubleSix.Late
