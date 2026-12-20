import DoubleSix.StaticTable

/-! Eliminate all empty-turn cycles simultaneously. The first argument
supplies moved successors. The second supplies forced passes. -/
namespace DoubleSix.PassBlock
open Full Unlimited
noncomputable section
variable (j : Bool)

def hybrid (x y : Node → ℝ) : Node → ℝ :=
  unpack fun b => update (left j x b) (right j x b) (capture y b)

def jump (x : Node → ℝ) : Node → ℝ :=
  unpack fun b => answer (left j x b) (right j x b)

theorem diagonal (x : Node → ℝ) : hybrid j x x = F j x := by
  simp only [hybrid,← bellman,write]

theorem increases {x y : Node → ℝ} (h : x ≤ y) (b : Position) :
    Increase (left j x b) (left j y b) ∧ Increase (right j y b) (right j x b) :=
  ⟨⟨rfl,moves_mono j h _,moves_mono j h _,moves_mono j h _⟩,
    rfl,neg_le_neg (moves_mono j h _),neg_le_neg (moves_mono j h _),
    neg_le_neg (moves_mono j h _)⟩

theorem both {x y u v : Node → ℝ} (h : x ≤ y) (e : u ≤ v) :
    hybrid j x u ≤ hybrid j y v :=
  increasing fun b => update_mono (ok x b) (increases j h b).1 (increases j h b).2
    (monotone_capture e b)

theorem jump_mono : Monotone (jump j) :=
  fun x y h => increasing fun b =>
    answer_mono (ok x b) (ok y b) (increases j h b).1 (increases j h b).2

theorem frozen (x : Node → ℝ) : jump j x = hybrid j x (jump j x) := by
  unfold hybrid jump
  simp only [read]
  exact congrArg unpack (funext fun b => updated (ok x b))

theorem closure {x y : Node → ℝ} (h : y ≤ hybrid j x y) : y ≤ jump j x := by
  apply le_of_blocks
  intro b
  have r := monotone_capture h b
  rw [hybrid,read] at r
  rw [jump,read]
  exact maximal (ok x b) r

theorem below {x : Node → ℝ} (h : x ≤ F j x) : x ≤ jump j x :=
  closure j (by rwa [diagonal])

theorem above {x : Node → ℝ} (h : x ≤ jump j x) : jump j x ≤ F j (jump j x) := by
  rw [← diagonal]
  exact (frozen j x).le.trans (both j h le_rfl)

theorem check {x : Node → ℝ} (h : jump j x=x) : F j x=x := by
  have t := frozen j x
  rw [h,diagonal] at t
  exact t.symm

theorem dominance {x : Node → ℝ} (h : jump j x ≤ x) : jump j x ≤ F j x :=
  (frozen j x).le.trans ((both j le_rfl h).trans (diagonal j x).le)

#print axioms diagonal
#print axioms frozen
#print axioms closure
#print axioms check
end
end DoubleSix.PassBlock
