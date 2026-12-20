import DoubleSix.HeatCoin

/-! A uniform exponential ceiling near one score edge, using no
asymptotic estimates. This includes k=0 and arbitrarily large fixed k. -/
namespace DoubleSix.Heat
open DoubleSix.Full DoubleSix.Contest DoubleSix.Boundary
open Filter Topology Set
noncomputable section

variable {k n m : ℕ} {q ε : ℝ}

def envelope (q : ℝ) (n m : ℕ) := (2:ℝ)^m / q^n

theorem envelope_law (one : 1 < q) (cap : q^(D k) ≤ 3/2) :
    Barrier k (envelope q) := by
  have g := zero_lt_one.trans one
  refine ⟨?_,?_⟩
  · intro m
    rw [envelope,pow_zero,div_one]
    exact one_le_pow₀ (by norm_num)
  intro n m
  have pos : 0 < envelope q n m := by unfold envelope; positivity
  refine ⟨envelope q n m * (3/2),envelope q n m / 2,by linarith,by linarith,
    by linarith,?_,?_⟩
  · intro j _ h
    calc
      envelope q (n-j) m = envelope q n m * q^(min n j) := by
        have e : q^n = q^(n-j)*q^(min n j) := by
          rw [← pow_add,show n-j+min n j=n by omega]
        unfold envelope
        rw [e]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ one.le ((min_le_right _ _).trans h)).trans cap) pos.le
  intro j hj lj
  have h : (2:ℝ)^(m-j) * 2 ≤ (2:ℝ)^m := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [le_div_iff₀ (by norm_num),envelope,envelope,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem base (k : ℕ) : ∃ q, 1 < q ∧ Barrier k (envelope q) := by
  have c : Continuous (fun x : ℝ => x^(D k)) := continuous_id.pow _
  have e : ∀ᶠ x in 𝓝 (1:ℝ), x^(D k) < 3/2 :=
    (c.continuousAt (x:=1)).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,b,⟨l,r⟩,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨q,p,h⟩ := exists_between r
  have cap : q^(D k) < 3/2 := all (show q ∈ Ioo a b from ⟨l.trans p,h⟩)
  exact ⟨q,p,envelope_law p cap.le⟩

theorem edge (k : ℕ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ n m : ℕ, 0 < n → n ≤ D k → N ≤ m → 0 < m → 1 ≤ F k n m + ε := by
  obtain ⟨q,p,b⟩ := base k
  obtain ⟨N,high⟩ := pow_unbounded_of_one_lt ((2:ℝ)^(D k)/ε) p
  refine ⟨N,?_⟩
  intro n m hn dn big hm
  have bound : F k m n ≤ (2:ℝ)^n / q^m := by
    rw [F,if_neg hm.ne',if_neg hn.ne']
    exact b.price (Contest.live m n)
  have qp := zero_lt_one.trans p
  have up := ((div_lt_iff₀ pos).mp high).le
  have g : (2:ℝ)^n ≤ ε * q^m := calc
    _ ≤ (2:ℝ)^(D k) := pow_le_pow_right₀ (by norm_num) dn
    _ ≤ q^N * ε := up
    _ ≤ q^m * ε := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.le big) pos.le
    _ = _ := mul_comm _ _
  have c := bound.trans ((div_le_iff₀ (pow_pos qp _)).mpr g)
  linarith only [Contest.flip k hn hm,c]

#print axioms edge
end
end DoubleSix.Heat
