import DoubleSix.CashFund

/-! While monitoring, charge the difference between the exact and
penalized trees. A deviation by the opponent can replace that charge
by zero as the fallback has its own uniform budget. -/
namespace DoubleSix.Cash.Witness
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)

def bill := cash (fun _ : S => f.amount w.n)
def margin (t : Tree S) := w.rate f * (bell i a t - bell i w.v t)

theorem bill_pos (t : Tree S) : 0 ≤ w.bill f t :=
  worst_pos (by norm_num : (0:ℝ) ≤ 2) abs_nonneg
    (fun _ => le_trans (by norm_num : (0:ℝ) ≤ 3) (f.size w.n)) _

theorem inspect (l r : Tree S) (d : D)
    (h : one i w.actor τ 2 abs (w.cap f) l none d ≤ w.margin f l + w.bill f l) :
    one i w.actor τ 2 abs (w.cap f) l (monitor i a w.n l r) d ≤
      w.rate f * (min (bell i a l) (bell i a r) - min (bell i w.v l) (bell i w.v r))
        + max (w.bill f l) (w.bill f r) := by
  rw [monitor]
  split
  next strict =>
    have p := sub_nonneg.mpr (min_le_min (bell_mono i w.lower l) (bell_mono i w.lower r))
    exact (le_max_of_le_left (w.reserve_cost f τ w.n l d)).trans
      (le_add_of_nonneg_left (mul_nonneg (w.positive f).le p))
  next good =>
    rw [min_eq_left (not_lt.mp good)]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (min_le_left _ _)) (w.positive f).le) (le_max_left _ _))

theorem main_cost (t : Tree S) (d : D) :
    one i w.actor τ 2 abs (w.cap f) t none d ≤ w.margin f t + w.bill f t := by
  induction t generalizing d with
  | pay r => simp [one,margin,bell,bill,cash,worst]
  | next s => exact le_add_of_nonneg_right (w.bill_pos f (.next s))
  | fork p l r x y =>
    change _ ≤ w.rate f * (bell i a _ - bell i w.v _) + max (w.bill f l) (w.bill f r)
    simp only [bell,one,decideAt,actor,watch]
    by_cases e : p=i
    · simp only [if_pos e,play,pick]
      split
      next q =>
        rw [Prob.use_left,max_eq_left q]
        exact (x _).trans (add_le_add (mul_le_mul_of_nonneg_left
          (sub_le_sub (le_max_left _ _) le_rfl) (w.positive f).le) (le_max_left _ _))
      next q =>
        rw [Prob.use_right,max_eq_right (le_of_not_ge q)]
        exact (y _).trans (add_le_add (mul_le_mul_of_nonneg_left
          (sub_le_sub (le_max_right _ _) le_rfl) (w.positive f).le) (le_max_right _ _))
    simp only [if_neg e,if_true,Bool.false_eq_true,if_false]
    apply Prob.upper
    · exact w.inspect f τ l r _ (x _)
    rw [min_comm (bell i a l),min_comm (bell i w.v l),max_comm]
    exact w.inspect f τ r l _ (y _)
  | toss p l r x y =>
    simp only [one,actor,watch]
    apply (p.mono (x _) (y _)).trans
    simp only [margin,bill,cash,worst,bell,Prob.add,Prob.mul,Prob.sub,le_refl]
  | raise t h =>
    simp only [one,actor,watch]
    apply (mul_le_mul_of_nonneg_left (h _) (by norm_num : (0:ℝ) ≤ 2)).trans
    simp only [margin,bill,cash,worst,bell]
    exact le_of_eq (by ring)

theorem drift (ok : Rules G) (s : S) (c : Mode) (d : D) :
    1 + one i w.actor τ 2 abs (w.cap f) (G s) c d ≤ w.cap f s c d := by
  rcases c with _ | n
  · have h := w.main_cost f τ (G s) d
    have m : w.bill f (G s) ≤ 2*f.amount w.n := ok.budget _ (f.size w.n) s
    have q : w.margin f (G s) ≤ w.rate f * (a s-(w.v s+w.d)) := by
      change w.rate f * (step G i a s - step G i w.v s) ≤ _
      rw [w.fixed]
      exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (w.slack s)) (w.positive f).le
    change _ ≤ w.rate f * (a s - w.v s)
    linarith only [h,m,q,w.costs f]
  exact w.fall_cost f τ ok n s d

theorem safe [Finite S] (ok : Rules G) (s : S) (c : Mode) : Safe G i w.actor s c := by
  obtain ⟨f⟩ : Nonempty (Funds G) := by
    exact funding ok
  intro D t d
  refine integrable_of_charge (w.cap_pos f) ?_ s c d
  intro z y j
  exact (le_add_of_nonneg_left zero_le_one).trans (w.drift f t ok z y j)

theorem guarantee [Finite S] (ok : Rules G) (hi : ∀ s, a s ≤ 3) (s : S) :
    Security G i w.actor s none (a s) := by
  refine ⟨w.safe ok s none,?_⟩
  intro E t d
  exact (w.safe ok s none t d).guarantee ok (w.gain t ok) 3 (w.height ok hi)

#print axioms drift
#print axioms guarantee
end
end DoubleSix.Cash.Witness
