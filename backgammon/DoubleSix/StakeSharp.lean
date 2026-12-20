import DoubleSix.StakeBlock

/-! Exact boundary for this class of comparison certificates. No lower
bound on the actual match probability is inferred from failure. -/
namespace DoubleSix.Stakes.Split
variable {U V : ℕ} {q M : ℝ}

theorem lower (hv : 0 < V) (hp : 0 < M) (pos : 0 < q) (eq : q*M=M+1) (u : ℕ) :
    FloorCurve (fun j => q^(V*j)) (fun j => 1/q^(u*j)) (V/M) (u/(V:ℝ)) := by
  have v : 0 < (V:ℝ) := Nat.cast_pos.mpr hv
  refine ⟨div_pos v hp,?_,?_⟩
  · intro j
    rw [div_mul_eq_mul_div,← Nat.cast_mul,one_add_div hp.ne',div_le_iff₀ hp]
    exact (stretch hp eq (V*j)).1
  intro j
  have k : (u/(V:ℝ))*(V/M*j) = (↑(u*j):ℝ)/M := by
    rw [← mul_assoc,div_mul_div_cancel₀ v.ne',div_mul_eq_mul_div,Nat.cast_mul]
  rw [k,one_sub_div hp.ne',div_le_div_iff₀ hp (pow_pos pos _),one_mul,mul_comm]
  exact (stretch hp eq (u*j)).2

theorem necessary (hv : 0 < V) (p : GeometricPlan U V q) : Above (U/(V:ℝ)) := by
  have sub := sub_pos.mpr p.1
  let M := 1/(q-1)
  have pos : 0 < M := one_div_pos.mpr sub
  have eq : q*M=M+1 := by
    have c : M*(q-1)=1 := div_mul_cancel₀ _ sub.ne'
    linarith only [c]
  have f := lower hv pos (zero_lt_one.trans p.1) eq U
  have high := below f p.2.2
  rcases le_total (11/10) (U/(V:ℝ)) with h|h
  · exact Or.inl h
  apply Or.inr
  refine ⟨high,?_⟩
  by_contra! bad
  exact obstruction f ⟨high,h,bad⟩ p.2.2

theorem sharp (hv : 0 < V) :
    (∃ q : ℝ, GeometricPlan U V q) ↔ Above (U/(V:ℝ)) :=
  ⟨fun ⟨_,p⟩ => necessary hv p, advanced hv⟩

theorem no_1097 : ¬ ∃ q : ℝ, GeometricPlan 1097 1000 q := by
  rw [sharp (by decide)]
  norm_num [Above,disc]

#print axioms sharp
#print axioms no_1097
end DoubleSix.Stakes.Split
