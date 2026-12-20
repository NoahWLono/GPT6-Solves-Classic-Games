import DoubleSix.DanceGap

/-! Only one-sided evidence on the exits is needed. This works in particular
for either extremum alone, or for any normalized fixed price. -/
namespace DoubleSix.Dance
open Unlimited Full
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)

theorem nosaddle {s : Node} (a : 0 < gap v s) : ¬ Cash.saddle (Cash.Board.table j) s := by
  intro h
  rw [gap,(v.saddle_iff s).mp h,sub_self] at a
  exact lt_irrefl _ a

include f

theorem certified {m n : ℝ} (hm : m ≤ mPlus v b) (hn : nMinus v b ≤ n) :
    min ((97*m-86*n)/61) (2/5) ≤ width (mPlus v b) (nMinus v b) := by
  exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith [(m_bounds v f).2.1]))

theorem one_solution {x : Node → ℝ} (hx : F j x=x) :
    min ((97*exit j x (theirs b false)-86*exit j x (ours b false))/61) (2/5)
      ≤ width (mPlus v b) (nMinus v b) :=
  certified v f (exit_mono j (v.greatest.2 hx) _) (exit_mono j (v.least.2 hx) _)

theorem from_m :
    min ((141*mPlus v b-258)/305) (2/5) ≤ width (mPlus v b) (nMinus v b) := by
  apply le_trans _ (one_solution v f v.greatest.1)
  exact min_le_min (by unfold mPlus; linarith [mean j v.greatest.1 b]) le_rfl

theorem from_n :
    min ((141*nMinus v b-291)/244) (2/5) ≤ width (mPlus v b) (nMinus v b) := by
  apply le_trans _ (one_solution v f v.least.1)
  exact min_le_min (by unfold nMinus; linarith [mean j v.least.1 b]) le_rfl

theorem evidence (y : Node → ℝ) (box : y ≤ fun _ => 3) (post : y ≤ F j y) :
    min ((97*exit j y (theirs b false)+86*exit j y (ours b true))/61) (2/5) ≤
        width (mPlus v b) (nMinus v b) := by
  have order := topmost v y box post
  rw [← sub_neg_eq_add,← mul_neg]
  apply certified v f (exit_mono j order _)
  rw [n_eq v f]
  exact neg_le_neg (exit_mono j order _)

theorem obstruction (a : 86*nMinus v b < 97*mPlus v b) :
    ¬Cash.saddle (Cash.Board.table j) (ours b false) ∧
    ¬Cash.saddle (Cash.Board.table j) (theirs b false) := by
  have p : 0 < width (mPlus v b) (nMinus v b) :=
    lt_min (by linarith) (by linarith [(m_bounds v f).2.1])
  have h := p.trans_le (our_gap v f)
  exact ⟨nosaddle v h,nosaddle v (by linarith [other_gap v f])⟩

theorem center_obstruction (w : Cash.Board.Solution false)
    (a : 86*nMinus w b < 97*mPlus w b) : ¬Cash.saddle (Cash.Board.table false) (b,false,none) :=
  nosaddle w ((lt_min (by linarith) (by linarith [(m_bounds w f).2.1])).trans_le (center_gap f w))

#print axioms one_solution
#print axioms from_m
#print axioms from_n
#print axioms evidence
#print axioms obstruction
#print axioms center_obstruction
end
end DoubleSix.Dance
