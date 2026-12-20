import DoubleSix.MatchCaps

/-! A concatenation inequality for standard opening scores.
The prefactor 1/2 handles the Crawford boundary in the first segment.
No independence of the optimal decisions on the two segments is assumed. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Coordinate DoubleSix.Boundary DoubleSix.Series

variable {k n m s t : ℕ}

theorem full_le (hk : 0 < k) (n m : ℕ) : F k n m ≤ 1 := by
  by_cases hm : m=0
  · simp [hm,F]; split <;> norm_num
  exact (lower hk (Nat.pos_of_ne_zero hm) (Nat.zero_le n)).trans (by simp [F])

theorem full_pos (hk : 0 < k) (n : ℕ) (hm : 0 < m) : 0 < F k n m :=
  lt_of_lt_of_le (mul_pos ((sequence hk).positive n) (by norm_num)) (half_price hk n hm)

theorem extra (hk : 0 < k) (s : ℕ) (le : t ≤ m) : F k s t ≤ F k s m := by
  by_cases z : s=0
  · simp [z,F]
  exact higher hk (Nat.pos_of_ne_zero z) le

theorem add_post (hk : 0 < k) (s n : ℕ) (hm : 1 < m) (le : t ≤ m) :
    F k s t * P k n ≤ F k (n+s) m := by
  have pos := (baseline hk s t).1
  let u := scale (F k s t) pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · rw [z,(sequence hk).base,mul_one,zero_add]
      exact extra hk s le
    by_cases small : n+s ≤ 1
    · have zs : s=0 := by omega
      rw [zs,Nat.add_zero,show F k 0 t = 1 by simp [F],one_mul]
      exact (baseline hk n m).2 hm
    have claim (i j : ℕ) (hi : 0 < i) (ij : i ≤ j) :
        u.eval (window (P k) n i) ≤ 1 * F k (n+s-j) m := by
      rw [one_mul,window,show u = scale _ pos by rfl,scaled]
      exact (ih (n-i) (by omega)).trans (lower hk (by omega) (by omega))
    have empty (j : ℕ) : u.eval 0 ≤ 1 * F k (n+s) (m-j) := by
      simpa [u] using (baseline hk (n+s) (m-j)).1
    have cover : Funding k (n+s) m (window (P k) n) u u 1 :=
      ⟨zero_lt_one,fun i j hi ij _ => claim i j hi ij,fun j _ _ => empty j,
       fun f hf _ => claim _ _ (by omega) (by omega),fun f _ _ => empty _,
       fun _ => le_max_right _ _⟩
    have h := cover.opening hk (by omega) hm
    rw [← (sequence hk).step (by omega : 0 < n),one_mul] at h
    exact (scaled pos _).ge.trans h

theorem sum_bound (hk : 0 < k) (s : ℕ) (ht : 0 < t) (n m : ℕ) :
    F k s t / 2 * F k n m ≤ F k (n+s) (m+t) := by
  let C := F k s t/2
  have pos := (baseline hk s t).1
  have price : 0 ≤ C := div_nonneg pos (by norm_num)
  suffices h : ∀ z i j : ℕ, i+j < z → C * F k i j ≤ F k (i+s) (j+t) from
    h (n+m+1) n m (by omega)
  intro z
  induction z with
  | zero => intro i j l; omega
  | succ z prev =>
    intro i j len
    by_cases zero : i=0
    · subst i
      rw [zero_add,show F k 0 j = 1 by simp [F],mul_one]
      exact (show C ≤ F k s t by unfold C; linarith only [pos]).trans (extra hk s (by omega))
    by_cases settled : j=0
    · subst j
      rw [F,if_neg zero,if_pos rfl,mul_zero]
      exact (baseline hk _ _).1
    have room := show 1 < j+t by omega
    have edge := add_post hk s i room (show t ≤ j+t by omega)
    by_cases a : i=1
    · subst i
      rw [Boundary.first] at edge
      exact (mul_le_of_le_one_right price (full_le hk _ _)).trans
        (by unfold C; linarith only [edge])
    by_cases b : j=1
    · subst j
      have p := mul_le_mul_of_nonneg_left (crawford_le hk (Nat.pos_of_ne_zero zero)) price
      have h := ((sequence hk).positive i).le
      exact p.trans (le_trans (mul_le_mul_of_nonneg_right
        (show C ≤ F k s t by unfold C; linarith only [pos]) h) edge)
    apply Shift.applies
    refine ⟨hk,by omega,by omega,by omega,by omega,Or.inl rfl,Or.inl rfl,price,?_,?_⟩
    · intro x xp
      exact (prev (i-x) j (by omega)).trans (lower hk (by omega) (by omega))
    intro x xp
    by_cases gone : j ≤ x
    · rw [Nat.sub_eq_zero_of_le gone,F,if_neg zero,if_pos rfl,mul_zero]
      exact (baseline hk _ _).1
    rw [show j+t-x=j-x+t by omega]
    exact prev i (j-x) (by omega)

theorem combined (n m s : ℕ) (ht : 0 < t) :
    standard s t / 2 * standard n m ≤ standard (n+s) (m+t) := by
  let k := n+s+(m+t)+1
  have hk : 0 < k := Nat.succ_pos _
  have e : n+s+(m+t)+1 ≤ 2^k := Nat.lt_two_pow_self.le
  rw [sufficient (n:=s) (m:=t) hk (by omega) (by omega),
    sufficient (n:=n) (m:=m) hk (by omega) (by omega)]
  exact sum_bound hk s ht n m

#print axioms add_post
#print axioms sum_bound
#print axioms combined
end DoubleSix.Contest
