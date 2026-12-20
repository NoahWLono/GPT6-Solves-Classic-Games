import DoubleSix.HeatEntropy

/-! Finite numerical consequences checked using natural-number
products. No computation of irrational bases or floating point. -/
namespace DoubleSix.Heat
open DoubleSix.Contest
variable {k n m : ℕ}

theorem upper_digits (p q u v : ℕ) (qp : p ≤ q) (pos : 0 < q) (pv : 0 < v)
    (limit : (q:ℝ)+p ≤ (Q k)^(D k)*q)
    (hn : 0 < n) (hm : 0 < m) (large : buffer k ≤ n)
    (test : q^(n-buffer k+m)*v^(D k) ≤
      u^(D k)*((q+p)^(n-buffer k)*(q-p)^m)) :
    F k n m ≤ (u:ℝ)/v := by
  refine rational_test p q qp pos limit hn hm large (by positivity) ?_
  have v0 : (0:ℝ) < v := by exact_mod_cast pv
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos v0 _)]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub qp] using
    (Nat.cast_le (α:=ℝ)).mpr test

theorem example_two : F 1 10900 10000 ≤ 4123/100000 := by
  exact_mod_cast upper_digits (k:=1) (n:=10900) (m:=10000)
    447 10447 4123 100000 (by decide) (by decide) (by decide)
    (by norm_num [Q,D]) (by decide) (by decide) (by decide) (by decide +kernel)

theorem example_four : F 2 10900 10000 ≤ 20734/100000 := by
  exact_mod_cast upper_digits (k:=2) (n:=10900) (m:=10000)
    111 2611 20734 100000 (by decide) (by decide) (by decide)
    (by norm_num [Q,D]) (by decide) (by decide) (by decide) (by decide +kernel)

theorem example_eight : F 3 10900 10000 ≤ 46486/100000 := by
  exact_mod_cast upper_digits (k:=3) (n:=10900) (m:=10000)
    219 5219 46486 100000 (by decide) (by decide) (by decide)
    (by norm_num [Q,D]) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms example_two
#print axioms example_four
#print axioms example_eight
end DoubleSix.Heat
