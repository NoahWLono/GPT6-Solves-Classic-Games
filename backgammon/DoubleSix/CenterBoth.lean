import DoubleSix.CenterTest

/-! Recover any Jacoby solution from an ordinary one, and conversely.
Thus one ordinary centered field per player sign suffices for both
extremal tables, even if the two extrema differ. -/
namespace DoubleSix.Center
open Full Unlimited Cash.Pivot.Whole
noncomputable section

def changeRule (j : Bool) (x : Node → ℝ) (s : Node) :=
  match s.2.2 with
  | none => price j (taker x) (s.1,s.2.1,())
  | some _ => x s

theorem taken (j : Bool) (x : Node → ℝ) : taker (changeRule j x)=taker x := rfl

theorem switches {k : Bool} {x : Node → ℝ} (h : F k x=x) (j : Bool) :
    F j (changeRule j x)=changeRule j x := by
  apply reassemble
  · rw [taken]
    funext s
    rcases s with ⟨r,p,⟨⟩⟩
    rfl
  intro i
  have u : sectionAt (changeRule j x) (some i) = sectionAt x (some i) := rfl
  have e : offer (changeRule j x) = offer x := rfl
  rw [u,e]
  exact owns h i

theorem identity {k : Bool} {x : Node → ℝ} (h : F k x=x) :
    changeRule k x=x := by
  funext s
  rcases s with ⟨b,p,_|i⟩
  · exact (congrFun (first_price h) (b,p,())).symm
  rfl

theorem back {k : Bool} {x : Node → ℝ} (h : F k x=x) (j : Bool) :
    changeRule k (changeRule j x)=x :=
  (show changeRule k (changeRule j x)=changeRule k x by
    funext s;rcases s with ⟨b,p,_|i⟩ <;> rfl).trans (identity h)

theorem switch_order (j : Bool) : Monotone (changeRule j) := by
  rintro x y h ⟨b,p,_|i⟩
  · exact price_order j (fun t => h (owned t)) (b,p,())
  exact h _

theorem both_low (j : Bool) :
    changeRule j (original false).low = (original j).low := by
  have a := switches (original false).least.1 j
  have b := switches (original j).least.1 false
  have l := (original false).least.2 b
  exact le_antisymm ((switch_order j l).trans_eq (back (original j).least.1 false))
    ((original j).least.2 a)

theorem both_high (j : Bool) :
    changeRule j (original false).high = (original j).high := by
  have a := switches (original false).greatest.1 j
  have b := switches (original j).greatest.1 false
  have l := (original false).greatest.2 b
  exact le_antisymm ((original j).greatest.2 a)
    ((back (original j).greatest.1 false).ge.trans (switch_order j l))

def extract (j : Bool) (z : Table) := changeRule j (expand z)

theorem regenerate (j : Bool) :
    extract j (sectionAt (original false).low none) = (original j).low ∧
    extract j (sectionAt (original false).high none) = (original j).high := by
  simp only [extract,recover (original false).least.1,recover (original false).greatest.1,
    both_low,both_high,and_self]

#print axioms switches
#print axioms back
#print axioms regenerate
end
end DoubleSix.Center
