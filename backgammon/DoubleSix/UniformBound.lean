import DoubleSix.UniformEdge

/-! A single additive reserve certifies the exponential rate at all
scores for every positive cap exponent. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section
variable {K T ε t a b B : ℝ} {h k n m : ℕ}

def fund (T B : ℝ) := 6+T*(1+24*B+B^2)

theorem sufficient (rt : Root H t) (ok : (family k).accepts a b)
    (pt : 0 ≤ T) (lim : b ≤ B) :
    log 2 ≤ MatchRate.reserve T t a b ∧ MatchRate.reserve T t a b ≤ fund T B := by
  obtain ⟨u,v,w⟩ := (family k).box ok
  have c := log_nonneg rt.1
  have e : log t ≤ log 2 := log_le_log (zero_lt_one.trans_le rt.1) (law.range rt).2
  have z : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have one : a^2 ≤ 1 := by nlinarith
  have sq : b^2 ≤ B^2 := pow_le_pow_left₀ w lim _
  unfold MatchRate.reserve fund
  exact ⟨by linarith only [c,mul_nonneg pt w,mul_nonneg pt (add_nonneg (sq_nonneg a) (sq_nonneg b))],
    by linarith only [z,e,mul_le_mul_of_nonneg_left (add_le_add one sq) pt,
      mul_le_mul_of_nonneg_left lim pt]⟩

theorem funded (hk : 0 < k) (ep : 0 < ε) (small : ε ≤ 1) (high : Big (exp (2*ε)) h)
    (pt : 0 < T) (size : (depth h:ℝ) ≤ T*ε) (a0 : log 2 ≤ K)
    (rt : Root H t) (ok : (family k).accepts a b) (close : log t ≤ a+ε)
    (money : MatchRate.reserve T t a b ≤ K) (n : ℕ) (hm : 0 < m) :
    cost k n m ≤ K + rate k n m + 3*ε*n := by
  have bound : ∀ s i j : ℕ, i+j < s → 0 < j → bidPrice k K T ε i j ≤ F k i j := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
      intro i j lt jp
      rcases le_or_gt i j with le|le
      · rw [affordable (edges hk) jp,budget]
        have v := Surface.nonneg (family k) pt.le (Nat.cast_nonneg i) (Nat.cast_nonneg j)
        linarith only [a0,v,leading hk le,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) i)]
      rcases le_or_gt (j:ℝ) (24*T) with room|room
      · rw [affordable (edges hk) jp,budget]
        have z := (face ok).worth pt.le (Nat.cast_nonneg i) (Nat.cast_nonneg j)
        unfold bid line at z
        unfold MatchRate.reserve at money
        linarith only [money,z,edge hk rt i jp,
          mul_le_mul_of_nonneg_right close (Nat.cast_nonneg (α:=ℝ) i),
          mul_le_mul_of_nonneg_right room ((family k).box ok).2.2,
          mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) i)]
      exact uniform_step ep small high pt size le room fun x y xy => ih x y (by omega)
  have c := (affordable (edges hk) hm).mp (bound _ n m (Nat.lt_succ_self _) hm)
  unfold budget at c
  exact c.trans (add_le_add_right (add_le_add_left
    (under (family k) pt.le (Nat.cast_nonneg n) (Nat.cast_nonneg m)) _) _)

theorem bound (hk : 0 < k) (ep : 0 < ε) (small : ε ≤ 1) (high : Big (exp (2*ε)) h)
    (pt : 0 < T) (size : (depth h:ℝ) ≤ T*ε) (lim : log 2 - log ε ≤ B)
    (n : ℕ) (hm : 0 < m) :
    cost k n m ≤ fund T B + rate k n m + 3*ε*n := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  obtain ⟨a,b,v,q,r⟩ := common_edge rt ep
  have z := sufficient rt (v k) pt.le (r.trans ((edge_size ep small).trans lim))
  exact funded hk ep small high pt size (z.1.trans z.2) rt (v k) q z.2 n hm

#print axioms funded
#print axioms bound
end
end DoubleSix.CapRate
