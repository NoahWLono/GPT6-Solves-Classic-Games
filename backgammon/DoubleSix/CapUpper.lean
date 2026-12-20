import DoubleSix.CapEdge

/-! Exponential upper bounds for fixed positive caps. In the short
score strip compare to a sufficient cap with another loss price.
Repeating the score pair then removes this temporary prefactor. -/
namespace DoubleSix.CapRate
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Exponential
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary DoubleSix.Series
noncomputable section

variable {k n m : ℕ} {A L C : ℝ}

theorem unblocked (k : ℕ) (hn : 2^k < n) (hm : 2^k < m) :
    F k n m = Heat.H k (Heat.child k n m) := by
  have u : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  have an := lt_of_le_of_lt u hn
  have am := lt_of_le_of_lt u hm
  let a := fun p s => decide (¬Cube.crawford (Contest.live n m) ∧ s < (Contest.live n m).away p)
  have same (j s) (h : s ≤ 2^k) : a j s = true := by
    apply decide_eq_true
    refine ⟨noCrawford an am,?_⟩
    cases j <;> simp only [Contest.live,if_true,Bool.false_eq_true,if_false] <;> omega
  have e (j s) (hs : 0 < s) :
      probability.eval (prizes k n m j s) = unit.eval (Heat.child k n m j s) := by
    rw [identity]
    cases j
    · exact gains _ an am hs
    exact loses _ an am hs
  rw [← Contest.price k (by omega) (by omega)]
  unfold stage matchLayer Heat.H
  rw [← identity (openingValue (layer k false _ (Heat.child _ _ _)))]
  exact le_antisymm
    (Heat.cmp same (i:=0) (l:=probability.eval 0) (identity _).ge (fun j s h _ => (e j s h).le))
    (Heat.cmp (fun j s h => (same j s h).symm) (i:=probability.eval 0) (l:=0)
      (identity _).le (fun j s h _ => (e j s h).ge))

def Bound (k : ℕ) (A L C : ℝ) (n m : ℕ) := F k n m*A^n*L^m ≤ C

theorem Test.advance (ok : Test k A L) (hk : 0 < k) (pc : 0 ≤ C)
    (hn : 2^k < n) (hm : 2^k < m)
    (prev : ∀ i j : ℕ, i+j < n+m → Bound k A L C i j) :
    Bound k A L C n m := by
  have pa := zero_lt_one.trans ok.gain
  have kp : 0 < (2:ℕ)^k := by positivity
  have pl := ok.loss
  let x : Units := ⟨A^n*L^m,0,by positivity⟩
  let y : Units := ⟨C,0,pc⟩
  have cmp : x.eval (Heat.H k (Heat.child k n m)) ≤ y.eval (Jc k A L) := by
    rw [Jc,← Heat.affine,← Heat.affine]
    apply Heat.mono
    intro p j jp _
    cases p
    · change A^n*L^m*F k (n-j) m+0 ≤ C*A^j+0
      have v := mul_le_mul_of_nonneg_right (prev (n-j) m (by omega)) (pow_nonneg pa.le j)
      have q : A^n ≤ A^(n-j) * A^j := by
        rw [← pow_add]
        exact pow_le_pow_right₀ ok.gain.le (by omega)
      have t := mul_le_mul_of_nonneg_left q
        (mul_nonneg (baseline hk (n-j) m).1 (pow_nonneg pl.le m))
      linarith only [v,t]
    change A^n*L^m*F k n (m-j)+0 ≤ C*L^j+0
    by_cases endMatch : m ≤ j
    · rw [Nat.sub_eq_zero_of_le endMatch,F,if_neg (by omega),if_pos rfl,mul_zero]
      linarith only [mul_nonneg pc (pow_nonneg pl.le j)]
    have v := mul_le_mul_of_nonneg_right (prev n (m-j) (by omega)) (pow_nonneg pl.le j)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_ge endMatch)] at v
    linarith only [v]
  rw [← unblocked k hn hm] at cmp
  have q := cmp.trans (y.mono ok.proof)
  change A^n*L^m*F k n m+0 ≤ C*1+0 at q
  unfold Bound
  linarith only [q]

theorem Test.budget (ok : Test k A L) (hk : 0 < k) :
    ∃ C, ∀ i j, Bound k A L C i j := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  have a := test_exists rt ok.gain (ok.below hk rt)
  let B := 1-A/t
  have p : 0 < B := a.loss
  have pA := zero_lt_one.trans ok.gain
  have kp : 0 < (2:ℕ)^k := by positivity
  let C := A^(2^k:ℕ)+2/B^(2^k:ℕ)
  have pc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,?_⟩
  suffices aux : ∀ s i j : ℕ, i+j < s → Bound k A L C i j from
    fun i j => aux _ i j (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => omega
  | succ s ih =>
    intro i j t
    have r := (baseline hk i j).1
    have w := mul_nonneg r (pow_nonneg pA.le i)
    have cost := mul_le_of_le_one_right w (pow_le_one₀ (n:=j) ok.loss.le ok.small)
    by_cases small : i ≤ 2^k
    · refine cost.trans ((mul_le_of_le_one_left (pow_nonneg pA.le i) (full_le hk i j)).trans
        ((pow_le_pow_right₀ ok.gain.le small).trans (le_add_of_nonneg_right ?_)))
      positivity
    by_cases zero : j=0
    · subst j
      unfold Bound
      rw [F,if_neg (by omega),if_pos rfl,zero_mul,zero_mul]
      exact pc
    by_cases short : j ≤ 2^k
    · have room : i ≤ 2^(i+j+1) := by
        have := Nat.lt_two_pow_self (n:=i+j+1)
        omega
      have h : F k i j ≤ standard i j := cap_order hk (Nat.succ_pos _) room short
      have z : F k i j*A^i*B^j ≤ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg pA.le _))
          (pow_nonneg p.le _)).trans (a.all i (Nat.pos_of_ne_zero zero))
      apply cost.trans
      apply le_trans _ (le_add_of_nonneg_left (pow_nonneg pA.le _))
      exact (le_div_iff₀ (pow_pos p _)).mpr
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le a.small short) w).trans z)
    exact ok.advance hk pc (by omega) (by omega) fun x y xy => ih x y (by omega)

theorem Test.all (ok : Test k A L) (hk : 0 < k) (n : ℕ) (hp : 0 < m) :
    F k n m*A^n*L^m ≤ 2 := by
  obtain ⟨C,ceiling⟩ := ok.budget hk
  have pa := zero_lt_one.trans ok.gain
  have kp : 0 < (2:ℕ)^k := by positivity
  have pl := ok.loss
  have rep (d : ℕ) : (F k n m*A^n*L^m/2)^d ≤ F k (d*n) (d*m)*A^(d*n)*L^(d*m) := by
    have f := (baseline hk n m).1
    induction d with
    | zero => simp [F]
    | succ d ih =>
      rw [pow_succ,Nat.succ_mul,Nat.succ_mul,pow_add,pow_add]
      refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
      have p := mul_le_mul_of_nonneg_right (sum_bound hk n hp (d*n) (d*m))
        (show 0 ≤ A^(d*n)*A^n*(L^(d*m)*L^m) by positivity)
      linarith only [p]
  by_contra! bad
  obtain ⟨d,a⟩ := pow_unbounded_of_one_lt C
    (show 1 < F k n m*A^n*L^m/2 by linarith only [bad])
  exact not_lt_of_ge ((rep d).trans (ceiling _ _)) a

#print axioms Test.all
end
end DoubleSix.CapRate
