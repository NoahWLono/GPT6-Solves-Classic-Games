import DoubleSix.ScorePair
import DoubleSix.FairCount

/-! Half the ordinary fair-series probability is a lower bound for all
standard opening scores. The jump inequality is a discrete maximum
principle on the trailing side of the diagonal. -/
namespace DoubleSix.Contest
open DoubleSix.Bernoulli

noncomputable abbrev G := race (1/2)

variable {k n m : ℕ}

theorem fair_order (m : ℕ) : Antitone (fun n => G n m) :=
  Bernoulli.left (by norm_num) (by norm_num) _

theorem behind (hn : 0 < n) (o : m ≤ n) : 2 * G n m ≤ 1 := by
  have l : G n m ≤ G m n :=
    (fair_order m o).trans (Bernoulli.right (by norm_num) (by norm_num) _ o)
  linarith only [l,show G n m + G m n = 1 from fair_flip _ _ (by omega)]

theorem shift (n m j : ℕ) :
    2 * G (n+1) (m+1-j) = G n (m+1-j) + G (n+1) (m-j) ∨ n=0 := by
  by_cases h : n=0
  · exact Or.inr h
  left
  by_cases a : j ≤ m
  · rw [show m+1-j=m-j+1 by omega]
    unfold G
    rw [recurrence]
    ring
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [show m+1-j=0 by omega,show m-j=0 by omega]
  simp [G,race]

theorem fair_jump (n m j : ℕ) (o : m ≤ n) :
    2 * G n m ≤ G (n-j) m + G n (m-j) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m=0 := by omega
    simp [G,race]
    norm_num
  | succ n rec =>
    induction m with
    | zero =>
      have l : G (n+1) 0 ≤ G (n+1-j) 0 := fair_order _ (Nat.sub_le _ _)
      simp only [G,race.eq_2] at l
      simpa [G,race] using l
    | succ m ih =>
      by_cases e : j=0
      · rw [e,Nat.sub_zero,Nat.sub_zero,two_mul]
      by_cases x : n+1 ≤ j
      · have l := behind (Nat.succ_pos n) o
        rw [Nat.sub_eq_zero_of_le x,Nat.sub_eq_zero_of_le (o.trans x)]
        simpa [G,race] using l
      by_cases a : m=n
      · subst m
        have u : G (n+1) (n+1) + G (n+1) (n+1) = 1 :=
          fair_flip _ _ (by omega)
        have v : G (n+1-j) (n+1) + G (n+1) (n+1-j) = 1 :=
          fair_flip _ _ (by omega)
        linarith
      have w : 2 * G (n+1-j) (m+1) = G (n-j) (m+1) + G (n+1-j) m := by
        rw [show n+1-j=n-j+1 by omega]
        unfold G
        rw [recurrence]
        ring
      have h := (shift n m j).resolve_right (by omega)
      have q : 2 * G (n+1) (m+1) = G n (m+1) + G (n+1) m := by
        unfold G
        rw [recurrence]
        ring
      linarith only [q,w,h,rec (m+1) (by omega),ih (by omega)]

theorem half_fair (hk : 0 < k) (n m : ℕ) : G n m ≤ 2 * F k n m := by
  suffices h : ∀ z i j, i+j < z → G i j ≤ 2 * F k i j from h (n+m+1) n m (by omega)
  intro z
  induction z with
  | zero => intro i j l; omega
  | succ z ih =>
    intro i j l
    by_cases e : i=0
    · norm_num [e,F,G,race]
    by_cases a : j=0
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
      simp [a,F,G,race]
    by_cases o : i ≤ j
    · have u := fair_order j (Nat.zero_le i)
      have v : G 0 j = 1 := race.eq_1 _ _
      linarith only [u,v,ahead hk (show 0 < i by omega) o]
    by_cases b : j=1
    · subst j
      rw [G,(edges _ _).1]
      linarith only [crawford_halves hk (show 0 < i by omega),(baseline hk i 1).1]
    apply mirror (by omega) (by omega)
    intro r hr _
    linarith only [fair_jump i j r (by omega),ih (i-r) j (by omega),ih i (j-r) (by omega)]

theorem fair_interval (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) :
    G n m / 2 ≤ F k n m ∧ F k n m ≤ (1+G n m) / 2 := by
  have e : G n m + G m n = 1 := fair_flip n m (by omega)
  constructor <;> linarith only [e,flip k hn hm,half_fair hk n m,half_fair hk m n]

#print axioms fair_jump
#print axioms fair_interval
end DoubleSix.Contest
