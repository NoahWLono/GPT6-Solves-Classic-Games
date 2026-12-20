import DoubleSix.GaussArea
import Mathlib.Tactic.FieldSimp

/-! Construction of the Gaussian survival function. Bound the positive
half-integral by a telescoping series. Its exact normalizing constant
need not be evaluated to state or apply the comparison theorem. -/
namespace DoubleSix.Bell
open Set Real
noncomputable section

variable {σ : ℝ}

def kernel (h : 1 ≤ σ) : Kernel where
  g x := exp (-(x^2/(2*σ)))
  pos x := exp_pos _
  down := by
    intro a b ha ab
    exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) (by linarith)))

variable (h : 1 ≤ σ)

theorem even (x : ℝ) : (kernel h).g (-x) = (kernel h).g x := by
  simp [kernel]

theorem top (x : ℝ) : (kernel h).g x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith)))

theorem telescope {x : ℝ} (hx : 0 ≤ x) :
    (kernel h).g x ≤ 12*σ/(x+1) - 12*σ/(x+2) := by
  have hs := zero_lt_one.trans_le h
  have d := exp_pos (x^2/(2*σ))
  have a := add_one_le_exp (x^2/(2*σ))
  have b := (div_le_iff₀ (by positivity : 0 < 2*σ)).mp
    (show x^2/(2*σ) ≤ exp (x^2/(2*σ)) - 1 by linarith only [a])
  change exp (-(x^2/(2*σ))) ≤ _
  rw [exp_neg]
  field_simp
  rw [div_le_div_iff₀ d (by positivity)]
  nlinarith only [h,hx,b,sq_nonneg (x-1)]

theorem total_bound (n : ℕ) :
    (kernel h).area n ≤ 12*σ - 12*σ/(n+1) := by
  induction n with
  | zero => simp [Kernel.zero]
  | succ n ih =>
    push_cast
    have e := (kernel h).upper (Nat.cast_nonneg n) (show (n:ℝ) ≤ n + 1 by linarith)
    rw [add_sub_cancel_left,one_mul] at e
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith only [e,ih,telescope h (Nat.cast_nonneg n)]

def levels (h : 1 ≤ σ) := (kernel h).area '' Ici (0:ℝ)
def mass (h : 1 ≤ σ) := sSup (levels h)

theorem finite_mass : BddAbove (levels h) := by
  refine ⟨12*σ,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hs := zero_lt_one.trans_le h
  exact ((kernel h).increasing hx hn.le).trans
    ((total_bound h n).trans (sub_le_self _ (by positivity)))

theorem full {x : ℝ} (hx : 0 ≤ x) : (kernel h).area x ≤ mass h :=
  le_csSup (finite_mass h) ⟨x,hx,rfl⟩

theorem positive : 0 < mass h := by
  have a := (kernel h).lower (x:=0) le_rfl zero_le_one
  rw [Kernel.zero,sub_zero,one_mul,zero_add] at a
  exact ((kernel h).pos 1).trans_le (a.trans (full h zero_le_one))

theorem limit : Filter.Tendsto (kernel h).area Filter.atTop (nhds (mass h)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,l⟩ := exists_lt_of_lt_csSup
      (show (levels h).Nonempty from ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩) hx
    exact Filter.eventually_atTop.2 ⟨y,fun _ e => l.trans_le ((kernel h).increasing hy e)⟩
  intro x hx
  exact Filter.eventually_atTop.2 ⟨0,fun _ e => (full h e).trans_lt hx⟩

#print axioms limit
end
end DoubleSix.Bell
