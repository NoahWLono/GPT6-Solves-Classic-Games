import DoubleSix.RateShape
import DoubleSix.ExpRound

/-! A finite family of prices for the whole quadrant. The gain mesh is
finite because the maximum win base is at most two. A small gain
concession makes it safe to truncate the loss mesh as well. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential Real
noncomputable section

structure Mesh (q : ℝ) (I B h : ℕ) : Prop where
  base : 1 < q
  win : 2 ≤ q^I
  loss : (q^B)⁻¹ ≤ 1-q⁻¹
  depth : Big q h

def member (q : ℝ) (I B h : ℕ) (i j : ℕ) : Prop :=
  0 < i ∧ i ≤ I ∧ j ≤ B ∧ J h (q^i) (q^j)⁻¹ ≤ 1

def included (q : ℝ) (I B h : ℕ) (a b : ℝ) :=
  (a=0 ∧ b=0) ∨ ∃ i j : ℕ, member q I B h i j ∧ a = i*log q ∧ b = j*log q

variable {q a b x y : ℝ} {I B h i j : ℕ}

theorem Mesh.test (mesh : Mesh q I B h) (hi : 0 < i) :
    Test (q^i) (q^j)⁻¹ ↔ J h (q^i) (q^j)⁻¹ ≤ 1 := by
  have w := mesh.base
  have l : 0 < q := zero_lt_one.trans w
  have big := mesh.depth.mono (le_self_pow₀ w.le hi.ne')
  exact big.check (one_lt_pow₀ w hi.ne') (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ w.le))

theorem Mesh.valid (mesh : Mesh q I B h) (inSet : included q I B h a b) :
    family.accepts a b := by
  rcases inSet with zero|⟨i,j,m,rfl,rfl⟩
  · exact Or.inl zero
  refine Or.inr ?_
  rw [exp_neg,exp_nat_mul,exp_nat_mul,exp_log (zero_lt_one.trans mesh.base)]
  exact (mesh.test m.1).mpr m.2.2.2

def Mesh.familyOf (mesh : Mesh q I B h) : Family where
  accepts := included q I B h
  flat := Or.inl ⟨rfl,rfl⟩
  box := fun ok => family.box (mesh.valid ok)

def approx (mesh : Mesh q I B h) (x y : ℝ) := support mesh.familyOf x y

theorem Mesh.lower (mesh : Mesh q I B h) (px : 0 ≤ x) (py : 0 ≤ y) :
    approx mesh x y ≤ rate x y :=
  maximal fun _ _ ok => (face (mesh.valid ok)).price _ _ px py

theorem floorStep {δ : ℝ} (p : 0 < δ) (low : 2*δ < a) (up : a ≤ I*δ) :
    ∃ i : ℕ, 0 < i ∧ i ≤ I ∧ i*δ ≤ a-δ ∧ a ≤ i*δ+2*δ := by
  have one : 1 ≤ (a-δ)/δ := (le_div_iff₀ p).mpr (by linarith only [low])
  let i := ⌊(a-δ)/δ⌋₊
  have ip : 1 ≤ i := Nat.le_floor (by simpa using one)
  have le : (i:ℝ)*δ ≤ a-δ := (le_div_iff₀ p).mp (Nat.floor_le (zero_le_one.trans one))
  have cnt : (i:ℝ) ≤ I := le_of_mul_le_mul_right (by linarith only [le,up,p]) p
  have lo := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((a-δ)/δ))
  refine ⟨i,ip,Nat.cast_le.mp cnt,le,?_⟩
  unfold i
  linarith only [lo]

theorem ceilStep {δ : ℝ} (p : 0 < δ) (pb : 0 ≤ b) (B : ℕ) :
    ∃ j : ℕ, j ≤ B ∧ j*δ ≤ b+δ ∧ (b ≤ j*δ ∨ j=B) := by
  let k := ⌈b/δ⌉₊
  have count : (k:ℝ)*δ ≤ b+δ := by
    have z := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg pb p.le)) p
    rw [add_mul,div_mul_cancel₀ _ p.ne'] at z
    exact z.le.trans (by rw [one_mul])
  rcases le_total k B with le|le
  · exact ⟨k,le,count,Or.inl ((div_le_iff₀ p).mp (Nat.le_ceil _))⟩
  exact ⟨B,le_rfl,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) p.le).trans count,Or.inr rfl⟩

theorem Mesh.snap (mesh : Mesh q I B h) (test : Test (exp a) (exp (-b)))
    (lo : 2*log q < a) :
    ∃ i j : ℕ, member q I B h i j ∧ a ≤ i*log q+2*log q ∧ j*log q ≤ b+log q := by
  have l := zero_lt_one.trans mesh.base
  have p := log_pos mesh.base
  obtain ⟨t,rt⟩ := Boundary.law.exists_root.exists
  have z := (test.below rt).le.trans ((Boundary.law.range rt).2.trans mesh.win)
  have high : a ≤ I*log q := by
    rwa [← log_pow,le_log_iff_exp_le (pow_pos l I)]
  obtain ⟨i,ip,cnt,le,err⟩ := floorStep p lo high
  have pb := neg_nonpos.mp (exp_le_one_iff.mp test.small)
  obtain ⟨j,room,loss,near⟩ := ceilStep p pb B
  refine ⟨i,j,⟨ip,cnt,room,(mesh.test ip).mp ?_⟩,err,loss⟩
  refine test.round (inv_nonneg.mpr l.le) (inv_le_one_of_one_le₀ mesh.base.le)
    (one_lt_pow₀ mesh.base ip.ne') ?_ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ mesh.base.le)) ?_
  · have e := exp_le_exp.mpr le
    rw [exp_nat_mul,exp_log l,exp_sub,exp_log l,div_eq_inv_mul] at e
    exact e
  rcases near with left|rfl
  · left
    have e := exp_le_exp.mpr (neg_le_neg left)
    rw [exp_neg,exp_nat_mul,exp_log l] at e
    exact e
  exact Or.inr mesh.loss

#print axioms Mesh.snap
end
end DoubleSix.MatchRate
