import DoubleSix.RaceCeiling

/-! Parameter-free dyadic bounds. A side can decline every offer
opportunity. Its opponent then wins at most six points per game, and
a victory by the restrained side is worth at least one point. -/
namespace DoubleSix.Contest
open DoubleSix.Bernoulli DoubleSix.Series DoubleSix.Boundary

def sixth (n : ℕ) : ℕ := (n+5)/6

noncomputable def fairRace (n m : ℕ) := race (1/2) (sixth n) m

variable {k n m : ℕ}

theorem sixth_step (hn : 0 < n) :
    sixth n = sixth (n-6)+1 := by unfold sixth; omega

theorem one_game (hk : 0 < k) (n : ℕ) :
    P k n ≤ (1/2 : ℝ)^(sixth n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=0
    · rw [e,(sequence hk).base,show sixth 0=0 by decide,pow_zero]
    have hn : 0 < n := by omega
    have rec := ih (n-6) (by omega)
    rw [(sequence hk).step hn,sixth_step hn,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right rec (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← law.constant ((sequence hk).positive _).le]
    exact law.mono fun j hj => (sequence hk).decreases (Nat.sub_le_sub_left hj.2 n)

theorem fair_bound (hk : 0 < k) (n : ℕ) (hm : 0 < m) :
    F k n m ≤ fairRace n m := by
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have u : (1:ℝ)/2 ≤ 1 := by norm_num
  have mc := Bernoulli.left p u
  have mr := Bernoulli.right p u
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    induction n using Nat.strong_induction_on with
    | h n ino =>
      by_cases a : n=0
      · simp [a,F,fairRace,show sixth 0=0 by decide,race]
      have hn : 0 < n := by omega
      by_cases b : m=1
      · subst m
        rw [fairRace,(edges _ _).1]
        exact (crawford_le hk hn).trans (one_game hk n)
      by_cases c : n=1
      · subst n
        rw [fairRace,show sixth 1=1 by decide,(edges _ _).2,show (1:ℝ)-1/2=1/2 by norm_num]
        linarith only [crawford_halves hk hm,flip k Nat.one_pos hm]
      cases m with
      | zero => omega
      | succ s =>
        let r := race (1/2)
        let x := r (sixth (n-6)) (s+1)
        let y := r (sixth n) s
        have y0 : 0 ≤ y := by
          have v := mr (sixth n) (Nat.zero_le s)
          rw [sixth_step hn,race.eq_2] at v
          unfold y
          rw [sixth_step hn]
          exact v
        have xy : y ≤ x := (mr (sixth n) (Nat.le_succ _)).trans
          (mc (s+1) (show sixth (n-6) ≤ sixth n by rw [sixth_step hn]; omega))
        have h := upper_price hk (show 1 < n by omega) (show 1 < s+1 by omega)
          (fun _ => 1) (x-y) y (sub_nonneg.mpr xy) y0
        have step : F k n (s+1) ≤ (x-y) * H (fun _ => 1) + y := by
          apply h
          · intro j hj bj
            rw [mul_one,sub_add_cancel]
            exact (ino (n-j) (by omega)).trans
              (mc (s+1) (show sixth (n-6) ≤ sixth (n-j) by unfold sixth; omega))
          intro j hj hs
          exact (im (s+1-j) (by omega) n (by omega)).trans
            (mr (sixth n) (show s+1-j ≤ s by omega))
        rw [law.fair] at step
        unfold fairRace
        rw [sixth_step hn,Bernoulli.recurrence,← sixth_step hn]
        change _ ≤ 1/2*x+(1-1/2)*y
        linarith only [step]

theorem two_sided (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) :
    1-fairRace m n ≤ F k n m ∧ F k n m ≤ fairRace n m :=
  ⟨by linarith only [fair_bound hk m hn,flip k hn hm],fair_bound hk n hm⟩

#print axioms one_game
#print axioms two_sided
end DoubleSix.Contest
