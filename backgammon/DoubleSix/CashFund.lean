import DoubleSix.CashGain

/-! Funding the fallback. In its last phase the player rolls without
offering, and passes any incoming offer. Before that, allow one
accepted double per remaining turn. -/
namespace DoubleSix.Cash
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}

structure Funds (G : Game S) where
  time : Clock G
  bound : ℝ
  ample : 3 ≤ bound
  cover : ∀ s, 3 + 3*time.w s ≤ bound

theorem funding [Finite S] (ok : Rules G) : Nonempty (Funds G) := by
  obtain ⟨w⟩ := time ok
  obtain ⟨B,h⟩ := (Set.finite_range (fun s => 3+3*w.w s)).bddAbove
  exact ⟨⟨w,max 3 B,le_max_left _ _,fun s => le_max_of_le_right (h ⟨s,rfl⟩)⟩⟩

namespace Funds
variable (f : Funds G)

def amount : ℕ → ℝ
| 0 => f.bound
| n+1 => 1 + 2*amount n

theorem size (n : ℕ) : 3 ≤ f.amount n := by
  induction n with
  | zero => exact f.ample
  | succ n ih => rw [amount];linarith

def reserve (s : S) : ℕ → ℝ
| 0 => 3 + 3*f.time.w s
| n+1 => f.amount (n+1)

theorem upper (s : S) (n : ℕ) : f.reserve s n ≤ f.amount n := by
  cases n
  · exact f.cover s
  exact le_rfl

theorem lower (s : S) (n : ℕ) : 3 ≤ f.reserve s n := by
  cases n
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (f.time.pos s))
  next n => exact f.size (n+1)

end Funds

namespace Witness
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)

def rate := (1+2*f.amount w.n)/w.d

theorem positive : 0 < w.rate f := by
  have h := f.size w.n
  exact div_pos (by linarith) w.pos

theorem costs : w.rate f * w.d = 1+2*f.amount w.n :=
  div_mul_cancel₀ _ w.pos.ne'

def cap : Price S Mode D := fun s c _ =>
  match c with
  | none => w.rate f * (a s-w.v s)
  | some n => f.reserve s n

theorem cap_pos : 0 ≤ (w.cap f : Price S Mode D) := by
  intro s c d
  rcases c with _|n
  · exact mul_nonneg (w.positive f).le (sub_nonneg.mpr (w.lower s))
  exact le_trans (by norm_num : (0:ℝ) ≤ 3) (f.lower s n)

theorem stop_bound {t : Tree S} (ok : valid t) (q : quiet i t) (d : D) :
    one i w.actor τ 2 abs (w.cap f) t (some 0) d ≤ 3+3*risk f.time.w t := by
  unfold risk
  induction t generalizing d with
  | pay r => simp only [one,worst,mul_zero,add_zero];exact ok.2
  | next _ => exact le_rfl
  | fork p l r x y =>
    simp only [one,actor,watch,worst]
    have h {z u : ℝ} (h : z ≤ u) : 3+3*z ≤ 3+3*u := by linarith
    by_cases e : p=i
    · simp only [decideAt,if_pos e,play,Prob.use_left]
      exact (x ok.1 q.1 _).trans (h (le_max_left _ _))
    exact Prob.upper _ ((x ok.1 q.1 _).trans (h (le_max_left _ _)))
      ((y ok.2 (q.2 e) _).trans (h (le_max_right _ _)))
  | toss p l r x y =>
    simp only [one,actor,watch,worst]
    apply (p.mono (x ok.1 q.1 _) (y ok.2 q.2 _)).trans
    rw [Prob.add,Prob.common,Prob.mul]
  | raise t ih => exact q.elim

theorem reserve_cost (n : ℕ) (t : Tree S) (d : D) :
    one i w.actor τ 2 abs (w.cap f) t (some (n+1)) d ≤ cash (fun _ => f.amount n) t := by
  unfold cash
  induction t generalizing d with
  | pay _ => exact le_rfl
  | next s => exact f.upper s n
  | fork p l r x y =>
    simp only [one,actor,watch,worst]
    exact Prob.upper _ (le_max_of_le_left (x _)) (le_max_of_le_right (y _))
  | toss p l r x y =>
    simp only [one,actor,watch,worst]
    exact p.mono (x _) (y _)
  | raise t ih =>
    simp only [one,actor,watch,worst]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

theorem fall_cost (ok : Rules G) (n : ℕ) (s : S) (d : D) :
    1 + one i w.actor τ 2 abs (w.cap f) (G s) (some n) d ≤ f.reserve s n := by
  cases n with
  | zero =>
    rw [Funds.reserve]
    linarith only [w.stop_bound f τ (ok.awards s) (ok.closed i s) d, f.time.drift s]
  | succ n =>
    rw [Funds.reserve,Funds.amount]
    exact add_le_add_left ((w.reserve_cost f τ n (G s) d).trans
      (ok.budget _ (f.size n) s)) 1

end Witness
end
end DoubleSix.Cash
