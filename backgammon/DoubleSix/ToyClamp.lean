import DoubleSix.ToySharp

/-! A closed form for a recurrent pair of alternating states.
If every choice but the returning branch has known price, the
unclipped affine fixed point needs just one pass through the gates. -/
namespace DoubleSix.Toy
noncomputable section

inductive Gates (t a : ℝ) : (ℝ → ℝ) → Prop
| affine : Gates t a (fun x => a+t*x)
| flat (c : ℝ) : Gates t a (fun _ => c)
| low {f : ℝ → ℝ} (c : ℝ) : Gates t a f → Gates t a (fun x => min c (f x))
| high {f : ℝ → ℝ} (c : ℝ) : Gates t a f → Gates t a (fun x => max c (f x))

namespace Gates
variable {t a b u x y : ℝ} {f g : ℝ → ℝ}

theorem slope (v : Gates t a f) (p : 0 ≤ t) (xy : x ≤ y) :
    f x ≤ f y ∧ f y ≤ f x + t*(y-x) := by
  have nonneg := mul_nonneg p (sub_nonneg.mpr xy)
  induction v with
  | affine =>
    dsimp only
    constructor <;> linarith only [nonneg]
  | flat c => exact ⟨le_rfl,le_add_of_nonneg_right nonneg⟩
  | low c _ ih =>
    exact ⟨min_le_min le_rfl ih.1,by
      dsimp only
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right nonneg) ih.2⟩
  | high c _ ih =>
    exact ⟨max_le_max le_rfl ih.1,by
      dsimp only
      rw [← max_add_add_right]
      exact max_le_max (le_add_of_nonneg_right nonneg) ih.2⟩

theorem once (v : Gates t a f) (lo : 0 ≤ t) (hi : t ≤ 1) (raw : a+t*x=x) :
    f (f x) = f x := by
  induction v with
  | affine => dsimp only; rw [raw,raw]
  | flat c => rfl
  | @low g c h ih =>
    dsimp only
    rcases le_total c (g x) with le|le
    · rw [min_eq_left le]
      have w := (h.slope lo le).2
      rw [ih] at w
      exact min_eq_left (by linarith only [w,mul_le_of_le_one_left (sub_nonneg.mpr le) hi])
    rw [min_eq_right le,ih,min_eq_right le]
  | @high g c h ih =>
    dsimp only
    rcases le_total c (g x) with le|le
    · rw [max_eq_right le,ih,max_eq_right le]
    rw [max_eq_left le]
    have w := (h.slope lo le).2
    rw [ih] at w
    exact max_eq_left (by linarith only [w,mul_le_of_le_one_left (sub_nonneg.mpr le) hi])

theorem scaled (v : Gates u b g) (lo : 0 ≤ t) (a : ℝ) :
    Gates (t*u) (a+t*b) (fun x => a+t*g x) := by
  induction v with
  | affine =>
    rw [show (fun x => a+t*(b+u*x)) = (fun x => a+t*b+t*u*x) by funext; ring]
    exact affine
  | flat c => exact flat _
  | low c _ ih =>
    simp only [mul_min_of_nonneg _ _ lo,← min_add_add_left]
    exact low _ ih
  | high c _ ih =>
    simp only [mul_max_of_nonneg _ _ lo,← max_add_add_left]
    exact high _ ih

theorem comp (v : Gates t a f) (w : Gates u b g) (lo : 0 ≤ t) :
    Gates (t*u) (a+t*b) (fun x => f (g x)) := by
  induction v with
  | affine => exact w.scaled lo a
  | flat c => exact flat _
  | low c _ ih => exact low _ ih
  | high c _ ih => exact high _ ih

theorem unique (v : Gates t a f) (lo : 0 ≤ t) (hi : t < 1) (p : f x=x) (q : f y=y) :
    x = y := by
  have less {i j} (e : f i=i) (d : f j=j) (lt : i<j) : False := by
    have h := (v.slope lo lt.le).2
    rw [e,d] at h
    linarith only [h,mul_lt_of_lt_one_left (sub_pos.mpr lt) hi]
  exact le_antisymm (le_of_not_gt (less q p)) (le_of_not_gt (less p q))

def raw (t a b : ℝ) := (a+t*b)/(1-t*t)

theorem pair (v : Gates t a f) (w : Gates t b g) (lo : 0 ≤ t) (hi : t < 1) :
    ∀ x, f (g x) = x ↔ x = f (g (raw t a b)) := by
  have p := mul_nonneg lo lo
  have q : t*t < 1 := (mul_le_of_le_one_left lo hi.le).trans_lt hi
  have eq : (a+t*b)+t*t*raw t a b=raw t a b := by
    have e : raw t a b*(1-t*t) = a+t*b := div_mul_cancel₀ _ (sub_pos.mpr q).ne'
    linarith only [e]
  have fix := (v.comp w lo).once p q.le eq
  intro x
  exact ⟨fun h => (v.comp w lo).unique p q h fix,fun e => e.symm ▸ fix⟩

#print axioms pair
end Gates
end
end DoubleSix.Toy
