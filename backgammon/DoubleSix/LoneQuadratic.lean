import DoubleSix.LoneOpening

/-! Exact range of common optimality of the one-checker prescription
for quadratic perturbations of signed point payments. -/
namespace DoubleSix.Lone.Toss
open DoubleSix.Full
noncomputable section

def adjust (u σ : ℝ) : Schedule :=
  ⟨fun j => sign j*2 + u*(4-2*σ),fun j => sign j*3 + u*(9-3*σ)⟩

def edge (z y : ℕ) :=
  ((ordinary z y:ℝ)*LoneHigh.table.scale)/((drift z y:ℝ)*do')

theorem bounds (u σ : ℝ) :
    (adjust u σ).basic = 2 ∧ (adjust u σ).premium = 3 ∧
    (adjust u σ).mid = u*(4-2*σ) ∧ (adjust u σ).bonus = u*(5-σ) := by
  simp only [Schedule.basic,Schedule.premium,Schedule.bonus,Schedule.mid,
    adjust,sign,Bool.false_eq_true,if_false,if_true]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem compare {z y : ℕ} (p : 0 < drift z y) (b : ℝ) :
    |b / LoneHigh.table.scale| * drift z y ≤ gap 0 (1/do') z y ↔
      |b| ≤ edge z y := by
  have m := do_pos
  have q : (0:ℝ) < LoneHigh.table.scale := Nat.cast_pos.mpr LoneHigh.sound.1
  have l : (0:ℝ) < drift z y := Nat.cast_pos.mpr p
  rw [gap,edge,abs_div,abs_of_pos q,zero_mul,zero_add]
  field_simp
  rw [div_le_div_iff₀ q m,le_div_iff₀ (mul_pos l m),mul_assoc]

theorem tests : 0 < drift 6 13 ∧ 0 < drift 7 17 ∧
    ordinary 6 13 * drift 7 17 ≤ ordinary 7 17 * drift 6 13 ∧
    3 * drift 6 13 * LoneFirst.table.scale ≤ 10 * ordinary 6 13 * LoneHigh.table.scale := by
  decide +kernel

theorem ordered : 3/10 ≤ edge 6 13 ∧ edge 6 13 ≤ edge 7 17 := by
  have m := do_pos
  have u : (0:ℝ) < drift 6 13 := Nat.cast_pos.mpr tests.1
  have v : (0:ℝ) < drift 7 17 := Nat.cast_pos.mpr tests.2.1
  have q : (0:ℝ) < LoneHigh.table.scale := Nat.cast_pos.mpr LoneHigh.sound.1
  constructor
  · rw [edge,div_le_div_iff₀ (by norm_num) (mul_pos u m)]
    have e : 3 * (drift 6 13:ℝ) * do' ≤ 10 * ordinary 6 13 * (LoneHigh.table.scale:ℝ) := by
      unfold do'
      exact_mod_cast tests.2.2.2
    linarith only [e]
  rw [edge,edge,div_le_div_iff₀ (mul_pos u m) (mul_pos v m)]
  have e : (ordinary 6 13:ℝ) * drift 7 17 ≤ (ordinary 7 17:ℝ)*drift 6 13 := by
    exact_mod_cast tests.2.2.1
  linarith only [mul_le_mul_of_nonneg_right e (mul_pos q m).le]

theorem tilt (u σ : ℝ) :
    (adjust u σ).model.Passes ↔ |u*(5-σ)| ≤ edge 6 13 := by
  obtain ⟨a,b,_,c⟩ := bounds u σ
  have s : mixS 2 3 = 0 := by unfold mixS; norm_num
  have o : mixO 2 3 = 1/do' := by unfold mixO; norm_num
  simp only [Schedule.model,Bundle.Passes,Tilt,a,b,c,s,o,compare tests.1,compare tests.2.1]
  exact ⟨And.left,fun h => ⟨h,h.trans ordered.2⟩⟩

theorem identity {u σ : ℝ} (fit : |u*(5-σ)| ≤ edge 6 13) :
    opening (adjust u σ) = u*((4+5*chance)-σ*(2+chance)) := by
  obtain ⟨_,_,a,b⟩ := bounds u σ
  rw [value_open _ ((tilt _ _).mpr fit),a,b]
  ring

#print axioms tilt
#print axioms identity
end
end DoubleSix.Lone.Toss
