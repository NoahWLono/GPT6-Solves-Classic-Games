import DoubleSix.CenterBoth
import DoubleSix.Threshold

/-! Use both extremal prices at an equal-board dance. No uniqueness
or symmetry of a single price vector is assumed. -/
namespace DoubleSix.Dance
open Unlimited Full Mirror
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j)

theorem twice (x : Node → ℝ) : reverse (reverse x) = x := by
  funext s
  rcases s with ⟨r,p,_|i⟩ <;> simp [reverse,Exchange.reflect,Mirror.flip]

theorem reverse_order {x y : Node → ℝ} (h : x ≤ y) : reverse y ≤ reverse x :=
  fun _ => neg_le_neg (h _)

theorem flips {x : Node → ℝ} (h : F j x=x) : F j (reverse x)=reverse x := by
  rw [commute,h]

theorem names : reverse v.high = v.low := by
  have a := v.greatest.2 (flips v.least.1)
  exact le_antisymm ((reverse_order a).trans_eq (twice _)) (v.least.2 (flips v.greatest.1))

theorem topmost (y : Node → ℝ) (box : y ≤ fun _ => 3) (post : y ≤ F j y) : y ≤ v.high := by
  obtain ⟨a,b,e⟩ := normalized_extrema j
  refine le_trans ?_ (v.greatest.2 e.highEq)
  apply ge_of_tendsto e.upper
  exact Filter.Eventually.of_forall fun n =>
    ((monotone j).monotone_iterate_of_le_map post (Nat.zero_le n)).trans
      ((monotone j).iterate n box)

def mPlus (b : Position) := exit j v.high (theirs b false)
def nMinus (b : Position) := exit j v.low (ours b false)
variable {b : Position}

theorem flip_exit (f : Five b) (c : Rights) :
    exit j v.low (b,false,c) = -exit j v.high (b,true,Mirror.flip c) := by
  have l := split_roll j f false c (reverse v.high)
  have h := split_roll j f true (Mirror.flip c) v.high
  rw [← names v]
  rw [rolled] at l
  simp only [reverse,Exchange.reflect,Bool.not_false,Bool.not_true] at h l ⊢
  linarith only [l,h]

theorem hi_box : v.high ≤ (fun _ => 3) :=
  fun s => (abs_le.mp (Cash.Board.box v.greatest.1 s)).2

theorem m_bounds (f : Five b) :
    -3 ≤ mPlus v b ∧ mPlus v b ≤ 3 ∧ -mPlus v b ≤ exit j v.high (theirs b true) := by
  have e : exit j v.low (theirs b false) = -exit j v.high (theirs b true) :=
    flip_exit v f (some true)
  have a := exit_mono j v.order (theirs b false)
  rw [e] at a
  have u : exit j v.high (theirs b true) ≤ 3 :=
    exit_upper j _ f (hi_box v) _ _
  exact ⟨(neg_le_neg u).trans a,exit_upper j _ f (hi_box v) _ _,neg_le.mp a⟩

theorem n_eq (f : Five b) : nMinus v b = -exit j v.high (ours b true) :=
  flip_exit v f (some false)

#print axioms names
#print axioms m_bounds
end
end DoubleSix.Dance
