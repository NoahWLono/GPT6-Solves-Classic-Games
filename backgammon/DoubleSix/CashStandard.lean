import DoubleSix.CashStops

/-! Every standard position has two optimal, safe security policies.
They form a saddle against unrestricted unilateral deviations exactly
at coordinates where the extremal normalized equations agree. -/
namespace DoubleSix.Cash
open Set Filter Topology
noncomputable section

variable {S : Type} {G : Game S} {i : Bool} {a b : S → ℝ}

theorem turn_over (greatest : IsGreatest {x | step G i x=x} b) :
    IsLeast {x | step G (!i) x=x} (-b) := by
  have eq : step G i b = b := greatest.1
  have swap (x : S → ℝ) : step G (!i) (-x) = -step G i x :=
    funext fun s => exchange i x (G s)
  refine ⟨(swap b).trans (congrArg Neg.neg eq),?_⟩
  intro x f
  have e := swap (-x)
  rw [neg_neg,show step G (!i) x = x from f] at e
  have h : step G i (-x) = -x := by simpa only [neg_neg] using congrArg Neg.neg e.symm
  intro s
  exact neg_le.mp (greatest.2 h s)

def saddle (G : Game S) (s : S) :=
  ∃ (r : ℝ) (C D : Type) (σ : Actor S C) (τ : Actor S D) (c : C) (d : D),
      Security G false σ s c r ∧ Security G true τ s d (-r)

theorem saddle_price {s : S} {r : ℝ} {C D : Type}
    {σ : Actor S C} {τ : Actor S D} {c : C} {d : D}
    (x : Security G false σ s c r) (y : Security G true τ s d (-r)) :
    expected G false σ τ s c d = r := by
  have lo := x.2 τ d
  have a := (x.1 τ d).opposite
  have hi := y.2 σ c
  change expected G true τ σ s d c = _ at a
  exact le_antisymm (neg_le_neg_iff.mp (hi.trans a.le)) lo

structure Optimum (G : Game S) (i : Bool) (x : S → ℝ) where
  proof : Witness G i x
  secure : ∀ s, Security G i proof.actor s none (x s)
  sharp : ∀ s, IsGreatest (guarantees G i s) (x s)

theorem attainable [Finite S] (ok : Rules G)
    (least : IsLeast {x | step G i x=x} a) (box : ∀ s, |a s| ≤ 3) :
    Nonempty (Optimum G i a) := by
  obtain ⟨w,h⟩ := best ok least box
  exact ⟨⟨w,fun s => (h s).1,fun s => (h s).2⟩⟩

theorem criterion (x : Optimum G false a) (y : Optimum G true (-b))
    (ab : a ≤ b) (s : S) : saddle G s ↔ a s = b s := by
  constructor
  · rintro ⟨r,C,D,σ,τ,c,d,h,k⟩
    have l : r ≤ a s := (x.sharp s).2 ⟨C,σ,c,h⟩
    have u : -r ≤ -b s := (y.sharp s).2 ⟨D,τ,d,k⟩
    exact le_antisymm (ab s) ((neg_le_neg_iff.mp u).trans l)
  intro e
  refine ⟨a s,Mode,Mode,x.proof.actor,y.proof.actor,none,none,x.secure s,?_⟩
  rw [e]
  exact y.secure s

namespace Board
open DoubleSix.Unlimited

structure Solution (j : Bool) where
  low : Node → ℝ
  high : Node → ℝ
  least : IsLeast {x | F j x=x} low
  greatest : IsGreatest {x | F j x=x} high
  maxGuarantee : Optimum (table j) false low
  minGuarantee : Optimum (table j) true (-high)

theorem Solution.order {j : Bool} (v : Solution j) : v.low ≤ v.high := v.least.2 v.greatest.1

theorem Solution.saddle_iff {j : Bool} (v : Solution j) (s : Node) :
    saddle (table j) s ↔ v.low s = v.high s :=
  criterion v.maxGuarantee v.minGuarantee v.order s

theorem solution (j : Bool) : Nonempty (Solution j) := by
  obtain ⟨a,b,e,u,v⟩ := Personal.limits j
  have x : IsLeast {x | F j x=x} a :=
    ⟨e.lowEq,fun _ hx => le_of_tendsto u (Eventually.of_forall fun n s =>
      (Personal.extremal_bound j hx n s).1)⟩
  have y : IsGreatest {x | F j x=x} b :=
    ⟨e.highEq,fun _ hx => ge_of_tendsto v (Eventually.of_forall fun n s =>
      (Personal.extremal_bound j hx n s).2)⟩
  have max : IsLeast {x | step (table j) false x=x} a := by rwa [compiled]
  have min : IsGreatest {x | step (table j) false x=x} b := by rwa [compiled]
  obtain ⟨A⟩ := attainable (certificate j) max (fun s => abs_le.mpr
    ⟨e.ordered.1 s,(e.ordered.2.1.trans e.ordered.2.2) s⟩)
  obtain ⟨B⟩ := attainable (certificate j) (turn_over min) (fun s => by
    rw [Pi.neg_apply,abs_neg]
    exact abs_le.mpr ⟨(e.ordered.1.trans e.ordered.2.1) s,e.ordered.2.2 s⟩)
  exact ⟨⟨a,b,x,y,A,B⟩⟩

theorem status (j : Bool) :
    ∃ a b,
      IsLeast {x | F j x=x} a ∧ IsGreatest {x | F j x=x} b ∧
      ∃ σ τ : Actor Node Mode, ∀ s,
        Security (table j) false σ s none (a s) ∧
        Security (table j) true τ s none (-(b s)) ∧
        IsGreatest (guarantees (table j) false s) (a s) ∧
        IsGreatest (guarantees (table j) true s) (-(b s)) ∧
        (saddle (table j) s ↔ a s=b s) := by
  obtain ⟨v⟩ := solution j
  exact ⟨v.low,v.high,v.least,v.greatest,v.maxGuarantee.proof.actor,
    v.minGuarantee.proof.actor,fun s => ⟨v.maxGuarantee.secure s,v.minGuarantee.secure s,
    v.maxGuarantee.sharp s,v.minGuarantee.sharp s,v.saddle_iff s⟩⟩

#print axioms status
end Board
end
end DoubleSix.Cash
