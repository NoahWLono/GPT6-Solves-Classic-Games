import DoubleSix.TiltTransport

/-! Two certified initial comparisons for each finite personal limit.
The finite game admits an additional step of doubling only by the
maximizer. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Personal (Levels ArenaNode e owner stake project pull permit)
open DoubleSix.Transport (roll formula)
open Function

variable {h : ℕ} {r : ℝ}

noncomputable def run (h : ℕ) (r : ℝ) := T _ (game (gameAt r h))
noncomputable def solved (h : ℕ) (r : ℝ) := value _ (game (gameAt r h))

theorem conjugate (r : ℝ) (x : Vector) (s : ArenaNode h) :
    run h r (pull true x) s =
      stake s.2.2 * (if s.2.1 = true ∧ h ≤ e s.2.2 then rolled r x (project true s)
                     else update r x (project true s)) := by
  rcases s with ⟨b,p,c⟩
  rw [run,formula,stake_rolled,permission,stake_pass]
  by_cases off : permit true p c = true
  · have yes := of_decide_eq_true off
    have cond : ¬(p=true ∧ h ≤ e c) := by
      rcases yes.2 with g | g
      · exact fun a => g a.1
      exact fun a => Nat.not_le.mpr g a.2
    have ok : mayOffer (b,p,owner true c) := yes.1
    obtain ⟨cost,own⟩ := Personal.doubles true off
    simp only [if_pos off,cond,if_false,project,update,if_pos ok,afterTake]
    have a : (gameAt r h).accepted p c = accept p c := rfl
    rw [a,stake_rolled,cost,own]
    cases p <;>
      simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
       mul_min_of_nonneg _ _ (Personal.pos c).le,mul_max_of_nonneg _ _ (Personal.pos c).le]
    all_goals rw [mul_comm (2:ℝ) (stake c),mul_assoc]
  rw [if_neg off]
  simp only [project]
  split
  · rfl
  rename_i n
  have no : ¬mayOffer (b,p,owner true c) := by
    intro z
    apply off
    refine decide_eq_true (And.intro z ?_)
    by_cases a : p=true
    · exact Or.inr (Nat.lt_of_not_ge fun l => n ⟨a,l⟩)
    exact Or.inl a
  simp [update,no]

theorem fixed_lower {x : Vector} (test : x ≤ update r x) (h : ℕ) :
    pull true x ≤ solved h r := by
  apply (enclose _ _ _ _ _ (equation _ _).le).1
  intro s
  rw [← run,conjugate]
  apply mul_le_mul_of_nonneg_left _ (Personal.pos _).le
  refine (test (project true s)).trans ?_
  split
  · rename_i ok
    have a : (project true s).2.1 = true := ok.1
    unfold update
    split
    · exact min_le_left _ _
    exact le_rfl
  exact le_rfl

theorem upper_start (lo : 1 ≤ r) (hi : r ≤ 2) (h : ℕ) :
    solved h r ≤ pull true high := by
  apply (enclose _ _ _ _ (equation _ _).ge _).2
  intro s
  rw [← run,conjugate]
  apply mul_le_mul_of_nonneg_left _ (Personal.pos _).le
  have u : boxed high := by intro; norm_num [high]
  split
  · exact (roll_box lo hi u _).2
  exact (update_box lo hi u _).2

theorem local_eq (r : ℝ) (x y : ArenaNode h → ℝ) (s : ArenaNode h) {n : ℕ}
    (level : e s.2.2 < n)
    (tail : ∀ z, e z.2.2 ≤ n → x z = y z) : run h r x s = run h r y s := by
  rcases s with ⟨b,p,c⟩
  change e c < n at level
  have aux (d : Levels h) (hd : e d ≤ n) :
      roll (gameAt r h) x b p d = roll (gameAt r h) y b p d := by
    apply le_antisymm
    · exact Transport.local_mono _ _ _ _ _ _ fun a t => (tail (a,t,d) hd).le
    exact Transport.local_mono _ _ _ _ _ _ fun a t => (tail (a,t,d) hd).ge
  have le : e (accept p c) ≤ n := by
    by_cases ok : e c < h+1
    · have he : e (accept p c) = e c + 1 :=
        congrArg Cube.Cube.exponent (accept_spec p c ok)
      omega
    unfold accept
    unfold e at ok
    rw [dif_neg ok]
    exact level.le
  rw [run,formula,formula,aux c level.le]
  have he : (gameAt r h).accepted p c = accept p c := rfl
  rw [he,aux _ le]

theorem untouched (r : ℝ) (x : Vector) (n : ℕ) (s : ArenaNode h) (small : e s.2.2 + n ≤ h) :
    (run h r)^[n] (pull true x) s = pull true ((update r)^[n] x) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have level : e s.2.2 < h-n := by omega
    rw [local_eq r _ (pull true ((update r)^[n] x)) s level (fun z hz => ih z (by omega))]
    rw [conjugate,if_neg (by intro a;omega)]
    rfl

#print axioms fixed_lower
#print axioms untouched
end DoubleSix.Tilt
