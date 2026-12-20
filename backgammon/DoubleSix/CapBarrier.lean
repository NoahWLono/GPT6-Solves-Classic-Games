import DoubleSix.CapSurface

/-! Only two score-edge estimates are needed to apply the same smooth
support construction to every fixed exponent, including no cube. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Contest DoubleSix.Coordinate
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

structure Edge (k : ℕ) : Prop where
  positive : ∀ n m, 0 < m → 0 < F k n m
  ahead : ∃ C : ℝ, ∀ n m, 0 < m → n ≤ m → cost k n m ≤ C
  strip : ∀ ε : ℝ, 0 < ε → ∃ a b C, (family k).accepts a b ∧
    ∀ n m, 0 < m → cost k n m ≤ C + (a+ε)*n

variable {K T ε t a b : ℝ} {k n m j : ℕ}

theorem edges (hk : 0 < k) : Edge k := by
  refine ⟨fun n _ hm => full_pos hk n hm,⟨log 2,?_⟩,?_⟩
  · intro n m hm le
    have room : 1/2 ≤ F k n m := by
      by_cases z : n=0
      · norm_num [z,F]
      exact Contest.ahead hk (Nat.pos_of_ne_zero z) le
    have c := log_le_log (by norm_num) room
    rw [log_div one_ne_zero (by norm_num),log_one] at c
    unfold cost
    linarith only [c]
  intro ε ep
  obtain ⟨t,rt⟩ := law.exists_root.exists
  obtain ⟨a,b,v,q⟩ := nearEdge k rt ep
  exact ⟨a,b,log 2+5*log t,v,fun n m hm => by
    linarith only [edge hk rt n hm,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) n)]⟩

def budget (k : ℕ) (K T ε : ℝ) (n m : ℕ) :=
  K + smooth (family k) T n m + 3*ε*n
def bidPrice (k : ℕ) (K T ε : ℝ) (n m : ℕ) := exp (-budget k K T ε n m)

theorem affordable (e : Edge k) (hm : 0 < m) :
    bidPrice k K T ε n m ≤ F k n m ↔ cost k n m ≤ budget k K T ε n m := by
  rw [bidPrice,cost,← le_log_iff_exp_le (e.positive _ _ hm)]
  constructor <;> intro g <;> linarith only [g]

theorem advance (ep : 0 < ε) (small : ε ≤ 1)
    (t0 : 0 < T) (scale : (Heat.D k:ℝ) ≤ T*ε)
    (le : m < n) (room : 24*T < m)
    (prev : ∀ i j : ℕ, i+j < n+m → 0 < j → bidPrice k K T ε i j ≤ F k i j) :
    bidPrice k K T ε n m ≤ F k n m := by
  have dt := scale.trans (mul_le_of_le_one_right t0.le small)
  have far : Heat.D k < m := by
    have : (Heat.D k:ℝ) < m := by linarith only [dt,t0,room]
    exact_mod_cast this
  have mp : 1 < m := (Heat.size k).trans far
  have yp : (1:ℝ) ≤ m := by exact_mod_cast mp.le
  have xy : (m:ℝ) ≤ n := by exact_mod_cast le.le
  obtain ⟨a,b,pa,pb,reject,win,loss⟩ :=
    Surface.step (family k) t0 ep small yp xy room.le
  have gain : 1 < exp (a+2*ε) := one_lt_exp_iff.mpr (by linarith only [pa,ep])
  have smallL : exp (-(b+ε)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg pb ep.le))
  have price : 1 ≤ Jc k (exp (a+2*ε)) (exp (-(b+ε))) := by
    by_contra! low
    exact reject (Or.inr ⟨gain,exp_pos _,smallL,low.le⟩)
  let u : Units := ⟨bidPrice k K T ε n m,0,(exp_pos _).le⟩
  have p : bidPrice k K T ε n m ≤ u.eval (Jc k (exp (a+2*ε)) (exp (-(b+ε)))) :=
    (show bidPrice k K T ε n m ≤ u.eval 1 by simp [u,Units.eval]).trans (u.mono price)
  apply p.trans
  rw [Jc,← Heat.affine,Heat.dynamic k (far.trans le) far]
  apply Heat.mono
  intro side i one size
  have hi : (1:ℝ) ≤ i := by exact_mod_cast one
  have d : (i:ℝ) ≤ T*ε := (Nat.cast_le.mpr size).trans scale
  cases side
  · apply le_trans _ (prev (n-i) m (by omega) (by omega))
    change bidPrice k K T ε n m * exp (a+2*ε)^i+0 ≤ _
    unfold bidPrice budget
    rw [add_zero,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub (by omega : i ≤ n)]
    linarith only [win _ hi d]
  apply le_trans _ (prev n (m-i) (by omega) (by omega))
  change bidPrice k K T ε n m * exp (-(b+ε))^i+0 ≤ _
  unfold bidPrice budget
  rw [add_zero,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub (by omega : i ≤ m)]
  linarith only [loss _ hi d]

theorem finite_error (e : Edge k) (ep : 0 < ε) (small : ε ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ n m : ℕ, 0 < m → cost k n m ≤ K + rate k n m + 3*ε*n := by
  obtain ⟨A,lead⟩ := e.ahead
  obtain ⟨a,b,C,ok,strip⟩ := e.strip ε ep
  let T := (Heat.D k:ℝ)/ε
  have d : (0:ℝ) < Heat.D k := Nat.cast_pos.mpr (Nat.zero_lt_one.trans (Heat.size k))
  have pt : 0 < T := div_pos d ep
  have size : (Heat.D k:ℝ) ≤ T*ε := (div_mul_cancel₀ _ ep.ne').ge
  let K := max 0 (max A (C + 24*T*b + T*(a^2+b^2)))
  have f : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have g : C + 24*T*b + T*(a^2+b^2) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have bound : ∀ s i j : ℕ, i+j < s → 0 < j → bidPrice k K T ε i j ≤ F k i j := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
      intro i j lt jp
      rcases le_or_gt i j with le|le
      · rw [affordable e jp,budget]
        have t := Surface.nonneg (family k) pt.le (Nat.cast_nonneg i) (Nat.cast_nonneg j)
        linarith only [f,t,lead i j jp le,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) i)]
      rcases le_or_gt (j:ℝ) (24*T) with room|room
      · rw [affordable e jp,budget]
        have z := (face ok).worth pt.le (Nat.cast_nonneg i) (Nat.cast_nonneg j)
        unfold bid line at z
        linarith only [g,z,strip i j jp,mul_le_mul_of_nonneg_right room ((family k).box ok).2.2,
          mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) i)]
      exact advance ep small pt size le room fun x y xy => ih x y (by omega)
  refine ⟨K,le_max_left _ _,?_⟩
  intro i j jp
  have c := (affordable e jp).mp (bound _ i j (Nat.lt_succ_self _) jp)
  unfold budget at c
  exact c.trans (add_le_add_right (add_le_add_left
    (under (family k) pt.le (Nat.cast_nonneg i) (Nat.cast_nonneg j)) _) _)

#print axioms finite_error
end
end DoubleSix.CapRate
