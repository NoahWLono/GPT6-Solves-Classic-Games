import DoubleSix.CashTake

/-! The monitor uses the price difference until a strict opposing
decision. The reserve pays for the rest of that path. -/
namespace DoubleSix.Cash.Witness
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}
variable (w : Witness G i a) (τ : Actor S D) (q K : ℝ)

def driftFactor (b : Bool) := bump (q/2) b*K
def account (b : Bool) (y z : ℝ) :=
  driftFactor q K b * (y-z) + bump q b*(3*q^w.n)

theorem nonneg_factor (pq : 2 ≤ q) (pk : 0 ≤ K) (b : Bool) :
    0 ≤ driftFactor q K b :=
  mul_nonneg (zero_le_one.trans (bump_ge (by linarith) _)) pk

theorem scan (pq : 2 ≤ q) (pk : 0 ≤ K) (b : Bool)
    (l r : Tree S) (hl : limited b l) (d : D)
    (h : one i w.actor τ q abs (w.exposure q K) l none d ≤
      w.account q K b (bell i a l) (bell i w.v l)) :
    one i w.actor τ q abs (w.exposure q K) l (monitor i a w.n l r) d ≤
      w.account q K b (min (bell i a l) (bell i a r)) (min (bell i w.v l) (bell i w.v r)) := by
  unfold account at *
  rw [monitor]
  split
  next lt =>
    have le := sub_nonneg.mpr (min_le_min (bell_mono i w.lower l) (bell_mono i w.lower r))
    exact (w.slot τ q K (by linarith) w.n b l hl d).trans
      (le_add_of_nonneg_left (mul_nonneg (nonneg_factor q K pq pk b) le))
  next ne =>
    rw [min_eq_left (not_lt.mp ne)]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (min_le_left _ _)) (nonneg_factor q K pq pk b)) le_rfl)

theorem monitor_cost (pq : 2 ≤ q) (pk : 0 ≤ K) (b : Bool) (t : Tree S)
    (h : limited b t) (d : D) :
    one i w.actor τ q abs (w.exposure q K) t none d ≤
      w.account q K b (bell i a t) (bell i w.v t) := by
  have q1 : 1 ≤ q := by linarith
  have q0 := zero_le_one.trans q1
  have z (b : Bool) : 3 ≤ bump q b*(3*q^w.n) :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ q1)).trans
      (le_mul_of_one_le_left (by positivity) (bump_ge q1 b))
  induction t generalizing b d with
  | pay x =>
    simp only [one,bell,account,sub_self,mul_zero,zero_add]
    exact (show |x| ≤ 3 from h).trans (z _)
  | next s =>
    change K*(a s-w.v s) ≤ driftFactor q K b*(a s-w.v s)+_
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pk (bump_ge (by linarith) b))
      (sub_nonneg.mpr (w.lower s))).trans (le_add_of_nonneg_right ((by norm_num : (0:ℝ) ≤ 3).trans (z b)))
  | fork p l r x y =>
    simp only [one,actor,decideAt,watch,bell]
    by_cases e : p=i
    · simp only [if_pos e,play,pick]
      split
      next le =>
        rw [Prob.use_left,max_eq_left le]
        exact (x _ h.1 _).trans (add_le_add (mul_le_mul_of_nonneg_left
          (sub_le_sub (le_max_left _ _) le_rfl) (nonneg_factor q K pq pk b)) le_rfl)
      next ne =>
        rw [Prob.use_right,max_eq_right (le_of_not_ge ne)]
        exact (y _ h.2 _).trans (add_le_add (mul_le_mul_of_nonneg_left
          (sub_le_sub (le_max_right _ _) le_rfl) (nonneg_factor q K pq pk b)) le_rfl)
    simp only [if_neg e,if_true,Bool.false_eq_true,if_false]
    apply Prob.upper
    · exact w.scan τ q K pq pk b l r h.1 _ (x _ h.1 _)
    rw [min_comm (bell i a l),min_comm (bell i w.v l)]
    exact w.scan τ q K pq pk b r l h.2 _ (y _ h.2 _)
  | toss p l r x y =>
    simp only [one,actor,watch]
    apply (p.mono (x _ h.1 _) (y _ h.2 _)).trans
    simp only [account,bell,Prob.add,Prob.common,Prob.mul,Prob.sub,le_refl]
  | raise t x =>
    change b=true ∧ limited false t at h
    obtain ⟨rfl,a⟩ := h
    simp only [one,actor,watch]
    apply (mul_le_mul_of_nonneg_left (x false a _) q0).trans
    simp [account,driftFactor,bump,bell]
    exact le_of_eq (by ring)

#print axioms monitor_cost
end
end DoubleSix.Cash.Witness
