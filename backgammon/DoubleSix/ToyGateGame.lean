import DoubleSix.ToyClamp

/-! Exact one-stake solution for the auxiliary game. An optional
number at a cube gate is the solved offer price, including the
opponent's choice. D and T use the same roller, S the other one. -/
namespace DoubleSix.Toy
noncomputable section

structure Stage where
  roller : Bool
  safe : ℝ
  intercept : ℝ
  atT : Option ℝ
  atS : Option ℝ
  atD : Option ℝ

def select (roller : Bool) (a b : ℝ) := if roller then min a b else max a b
def gate (roller : Bool) (price : Option ℝ) (x : ℝ) :=
  match price with
  | none => x
  | some y => select roller y x

def Stage.eval (d : Stage) (t x : ℝ) :=
  let risk := d.intercept+t*x
  let visit := gate d.roller d.atT (select d.roller d.safe risk)
  let start := gate (!d.roller) d.atS visit
  gate d.roller d.atD start

theorem Gates.select_gate {t a : ℝ} {f : ℝ → ℝ} (h : Gates t a f)
    (roller : Bool) (price : Option ℝ) : Gates t a (fun x => gate roller price (f x)) := by
  cases price with
  | none => exact h
  | some y =>
    cases roller
    · exact h.high y
    exact h.low y

theorem Stage.gated (d : Stage) (t : ℝ) : Gates t d.intercept (d.eval t) :=
  (((Gates.affine (t:=t) (a:=d.intercept)).select_gate d.roller (some d.safe)
    ).select_gate d.roller d.atT |>.select_gate (!d.roller) d.atS).select_gate d.roller d.atD

def close (d e : Stage) (t : ℝ) :=
  d.eval t (e.eval t (Gates.raw t d.intercept e.intercept))

theorem cyclic {r : ℝ} (low : Stakes.Split.Low r) (d e : Stage) :
    let t := 1-w r
    ∀ x y, (x=d.eval t y ∧ y=e.eval t x) ↔ (x=close d e t ∧ y=close e d t) := by
  intro t
  have nt : 0 ≤ t := sub_nonneg.mpr (odds low).stop
  have small : t < 1 := by unfold t; linarith only [(odds low).triple]
  have a (z) : d.eval t (e.eval t z) = z ↔ z=close d e t :=
    (d.gated t).pair (e.gated t) nt small z
  have b (z) : e.eval t (d.eval t z) = z ↔ z=close e d t :=
    (e.gated t).pair (d.gated t) nt small z
  have fixed := (a _).mpr rfl
  have other := (b (e.eval t (close d e t))).mp (congrArg (e.eval t) fixed)
  intro x y
  constructor
  · rintro ⟨p,q⟩
    exact ⟨(a x).mp ((congrArg (d.eval t) q.symm).trans p.symm),
      (b y).mp ((congrArg (e.eval t) p.symm).trans q.symm)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨(fixed.symm.trans (congrArg (d.eval t) other)),other.symm⟩

#print axioms cyclic
end
end DoubleSix.Toy
