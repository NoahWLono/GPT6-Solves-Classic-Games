import DoubleSix.TiltAxis
import DoubleSix.TiltLower
import DoubleSix.TiltUpper

/-! A phase boundary in the actual standard game. Bound critical by
any uniform exponential rate, and get such a rate at every larger
rational. -/
namespace DoubleSix.Tilt
open DoubleSix.Contest DoubleSix.Stakes

variable {a b q : ℝ} {A B U V : ℕ}

theorem between (low : 0 ≤ a) (lt : a < b) :
    ∃ i j : ℕ, 0 < j ∧ a < i/(j:ℝ) ∧ i/(j:ℝ) < b := by
  obtain ⟨r,left,right⟩ := exists_rat_btwn lt
  have nn := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp (low.trans left.le))
  refine ⟨r.num.toNat,r.den,r.den_pos,?_⟩
  have eq : (r.num.toNat:ℝ) / r.den = (r:ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg nn
  rw [eq]
  exact ⟨left,right⟩

def Rates (U V : ℕ) : Prop := ∃ q : ℝ, 1 < q ∧ ∀ k : ℕ, 0 < k → ∀ n m,
    F k n m * q^(V*n) ≤ q^(U*(m-1))

theorem threshold_lower {k n m N : ℕ} (hk : 0 < k) (Nk : N ≤ 2^k)
    (nN : n ≤ N) (mN : m ≤ N) :
    critical*m-n ≤ 14*N*F k n m :=
  match_lower hk Nk start stop (threshold.2.2 k) nN mN

theorem ray (ab : B ≤ A) (bp : 0 < B) (t : ℕ) (tp : 0 < t) :
    critical*B-A ≤ 14*A*F (A*t) (A*t) (B*t) := by
  have ap := Nat.mul_pos (bp.trans_le ab) tp
  have h := threshold_lower ap Nat.lt_two_pow_self.le le_rfl (Nat.mul_le_mul_right t ab)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr tp)
  linarith only [h]

theorem squeeze (high : Rates U V) (ab : B ≤ A) (bp : 0 < B)
    (cross : U*B < V*A) : critical*B ≤ A := by
  obtain ⟨q,one,upper⟩ := high
  by_contra! hi
  have delta := sub_pos.mpr hi
  obtain ⟨j,tall⟩ := pow_unbounded_of_one_lt (14*A/(critical*B-A)) one
  let t := j+1
  have tp : 0 < t := Nat.succ_pos _
  have ap := Nat.mul_pos (bp.trans_le ab) tp
  have h := upper _ ap (A*t) (B*t)
  have lag : U*(B*t-1)+j ≤ V*(A*t) := by
    have e := Nat.mul_le_mul_left U (Nat.sub_le (B*t) 1)
    have f := Nat.mul_le_mul_right t cross
    rw [Nat.succ_mul] at f
    rw [← Nat.mul_assoc] at e ⊢
    unfold t at *
    omega
  have hiq := zero_lt_one.trans one
  have sub : F (A*t) (A*t) (B*t) * q^j ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hiq (U*(B*t-1)))
    rw [one_mul,mul_assoc,← pow_add,add_comm j]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one.le lag)
      (baseline ap _ _).1).trans h
  have x := (div_lt_iff₀ delta).mp tall
  have y := mul_le_mul_of_nonneg_right (ray ab bp t tp) (pow_pos hiq j).le
  have z := mul_le_mul_of_nonneg_left sub (show 0 ≤ 14*(A:ℝ) by positivity)
  linarith only [x,y,z]

theorem lower_rate (hv : 0 < V) (uv : V ≤ U) (high : Rates U V) :
    critical ≤ U/(V:ℝ) := by
  by_contra! h
  have p := Nat.cast_pos (α:=ℝ) |>.mpr hv
  obtain ⟨i,j,left,between,right⟩ := between (by positivity) h
  have d := Nat.cast_pos (α:=ℝ) |>.mpr left
  have a : 1 ≤ U/(V:ℝ) := (one_le_div p).mpr (Nat.cast_le.mpr uv)
  have ab : j ≤ i := by exact_mod_cast (one_le_div d).mp (a.trans between.le)
  have z : U*j < V*i := by
    have e := (div_lt_div_iff₀ p d).mp between
    rw [mul_comm (i:ℝ)] at e
    exact_mod_cast e
  exact not_lt_of_ge ((le_div_iff₀ d).mpr (squeeze high ab left z)) right

#print axioms lower_rate
end DoubleSix.Tilt
