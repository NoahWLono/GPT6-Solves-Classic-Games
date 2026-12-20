import DoubleSix.TiltBank
import DoubleSix.TiltPhase

/-! Transfer the integrated biased race to standard match play. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Contest DoubleSix.Coordinate DoubleSix.Boundary

variable {k n m N : ℕ} {r : ℝ}
def Fund (k N : ℕ) (r : ℝ) (z : ℕ) :=
  ∀ i j : ℕ, i ≤ N → j ≤ N → i+j < z → bank r i j ≤ 14*N*F k i j

theorem Fund.inside (hz : Fund k N r (n+m)) (hn : 1<n) (hm : 1<m)
    (nN : n ≤ N) (mN : m ≤ N) (lo : 1 ≤ r) (hi : r ≤ 2) (Nk : N ≤ 2^k) :
    slope r n m * W k r + bank r n m ≤ 14*N*F k n m := by
  obtain ⟨pos,cap⟩ := unit_price lo hi n m
  let u : Units := ⟨slope r n m,bank r n m,pos⟩
  have top : bank r n m ≤ 2*N := (bank_cap lo hi n m).2.trans
    (mul_le_mul hi (Nat.cast_le.mpr mN) (Nat.cast_nonneg _) (by norm_num))
  have cmp : Twin (trial (k+1) k r) (stage k n m) (Joint N n) u
      (timesP (14*N) (factor_nonneg N)) := by
    apply Joint.priced hn hm nN mN Nk
    · intro a b small p eq
      rw [times_eval,gains k hn hm p]
      change slope r n m*a + bank r n m ≤ 14*N*F k (n-b) m
      by_cases won : n ≤ b
      · rw [Nat.sub_eq_zero_of_le won,F,if_pos rfl,mul_one]
        have lim : (a:ℝ) ≤ 12*N := by exact_mod_cast small
        linarith only [top,lim,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) a) cap]
      rw [eq.resolve_right won]
      exact (bank_win lo hi (le_of_not_ge won)).trans (hz _ _ (by omega) mN (by omega))
    intro a b le p
    rw [times_eval,loses k hn hm p]
    change slope r n m*(-(r*a)) + bank r n m ≤ 14*N*F k n (m-b)
    refine le_trans ?_ ((bank_loss lo hi n m b).trans (hz n _ nN (by omega) (by omega)))
    exact add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (zero_le_one.trans lo))) pos) _
  have h := cmp.opening (i:=0) (j:=1) (by
    rw [times_eval,chance]
    change slope r n m*0+bank r n m ≤ _
    linarith only [top,Nat.cast_nonneg (α:=ℝ) N])
      (.same rfl (show 1 ≤ 2*N by omega))
  rw [times_eval,price k (by omega : 0<n) (by omega : 0<m)] at h
  exact h

theorem integrated (hk : 0 < k) (Nk : N ≤ 2^k) (lo : 1 ≤ r) (hi : r ≤ 2)
    (edge : 0 ≤ W 0 r) (good : 0 ≤ W k r) (nN : n ≤ N) (mN : m ≤ N) :
    bank r n m ≤ 14*N*F k n m := by
  suffices base : ∀ z, Fund k N r z from base (n+m+1) n m nN mN (by omega)
  intro z
  induction z with
  | zero => intro i j _ _ l; omega
  | succ z prev =>
    intro i j iN jN len
    have pos := factor_nonneg N
    have up : bank r i j ≤ 2*N := (bank_cap lo hi i j).2.trans
      (mul_le_mul hi (Nat.cast_le.mpr jN) (Nat.cast_nonneg _) (by norm_num))
    by_cases a : i=0
    · rw [F,if_pos a]
      linarith only [up,pos]
    have ip : 0 < i := by omega
    by_cases b : i ≤ j
    · linarith only [up,pos,mul_le_mul_of_nonneg_left (ahead hk ip b) pos]
    have base := (baseline hk i j).1
    by_cases e : j=0
    · subst j
      rw [bank]
      exact mul_nonneg pos base
    by_cases c : j=1
    · subst j
      have nn : (1:ℝ) ≤ N := by exact_mod_cast jN
      rw [bank,bank,zero_add,slope,(Bernoulli.edges _ _).1,mul_comm r]
      exact (bias_edge hk lo hi edge ip).trans
        (mul_le_mul_of_nonneg_right (by linarith only [nn]) base)
    have p : Fund k N r (i+j) :=
      fun x y xN yN lt => prev x y xN yN (by omega)
    exact (le_add_of_nonneg_left (mul_nonneg (unit_price lo hi i j).1 good)).trans
      (p.inside (by omega) (by omega) iN jN lo hi Nk)

theorem at_critical (hk : 0 < k) (Nk : N ≤ 2^k) (nN : n ≤ N) (mN : m ≤ N) :
    bank critical n m ≤ 14*N*F k n m :=
  integrated hk Nk start stop (threshold.2.2 0) (threshold.2.2 k) nN mN

#print axioms integrated
#print axioms at_critical
end DoubleSix.Tilt
