import DoubleSix.Grid
import DoubleSix.Extremal

/-! Every separated state has a unique normalized unlimited-cube
equity. A finite rational computation agrees with all real fixed
points, including both extremal solutions. -/
namespace DoubleSix.OpenRace
open DoubleSix.Unlimited DoubleSix.Rules DoubleSix.Rules.Race
open DoubleSix.Full DoubleSix.Arena DoubleSix.Executable
open DoubleSix.Personal (seed seed_level seed_proj pull before_limit)

variable (j : Bool)

/-- Even arbitrary real boundary vectors are forgotten after H steps. -/
theorem forget (x y : Node → ℝ) (s : Node) (a : apart s.1.val)
    (n : ℕ) (le : horizon s.1.val ≤ n) :
    (F j)^[n] x s = (F j)^[n] y s := by
  let g := game (Personal.money false j (n+1))
  obtain ⟨p,surv,h⟩ := dependence _ g (pull false x) (pull false y) n (seed n s)
  have eq := disappears surv s.1.property.1 a le
  rw [eq,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  change (Personal.P false j (n+1))^[n] (pull false x) (seed n s) =
    (Personal.P false j (n+1))^[n] (pull false y) (seed n s) at h
  rw [before_limit _ _ x n _ (seed_level n s),before_limit _ _ y n _ (seed_level n s),
    pull,pull,seed_proj] at h
  exact mul_left_cancel₀ (Personal.pos _).ne' h

theorem unique_at {x y : Node → ℝ} (hx : F j x = x) (hy : F j y = y)
    (s : Node) (a : apart s.1.val) : x s = y s := by
  have eq := forget j x y s a _ le_rfl
  rwa [Function.iterate_fixed hx,Function.iterate_fixed hy] at eq

theorem extrema_agree (size : Enumerate.Fifteen) (s : Node) (a : apart s.1.val) :
    Extremal.lower j size s = Extremal.upper j size s := by
  have sol := Extremal.solves j size
  have h := unique_at j sol.1.1 sol.2.1.1 s a
  exact Rat.cast_injective (α:=ℝ) h

def stepQ (u : Vector Rights) (s : Node) : ℚ :=
  if mayOffer s then
    if s.2.1 then min (step (unitRoll j) u s) (max (-1) (2 * step (unitRoll j) u (afterTake s)))
    else max (step (unitRoll j) u s) (min 1 (2 * step (unitRoll j) u (afterTake s)))
  else step (unitRoll j) u s

theorem step_correct (u : Vector Rights) : embed (stepQ j u) = F j (embed u) := by
  funext s
  unfold F R
  rw [← exact_step]
  simp only [embed,stepQ]
  split
  · split <;> simp
  · rfl

def estimate (n : ℕ) : Vector Rights := (stepQ j)^[n] (fun _ => 0)

theorem correct_at {x : Node → ℝ} (hx : F j x = x) (s : Node)
    (a : apart s.1.val) {n : ℕ} (le : horizon s.1.val ≤ n) :
    embed (estimate j n) s = x s := by
  have q : embed (estimate j n) = (F j)^[n] (fun _ => 0) := by
    clear le
    induction n with
    | zero => funext t; simp [estimate,embed]
    | succ n ih =>
      unfold estimate at *
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step_correct,ih]
  rw [q,forget j _ x s a n le,Function.iterate_fixed hx]

def solve (s : Node) := estimate j (horizon s.1.val) s

theorem exact_solve {x : Node → ℝ} (hx : F j x = x) (s : Node) (a : apart s.1.val) :
    (solve j s : ℝ) = x s := correct_at j hx s a le_rfl

theorem exact_roll {x : Node → ℝ} (hx : F j x = x) (s : Node) (a : apart s.1.val) :
    embed (step (unitRoll j) (solve j)) s = R j x s := by
  rw [exact_step]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply local_step _ _ (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    a trivial le_rfl
  intro t sep _ _
  rw [show embed (solve j) t = x t from exact_solve j hx t sep,sub_self,abs_zero]


def play (s : Node) (c : Rights) (d : Roll) : Plays s d :=
  checker (unitRoll j) (solve j) s c d

theorem checker_optimal {x : Node → ℝ} (hx : F j x = x) (s : Node)
    (a : apart s.1.val) (c : Rights) {d : Roll} (hd : d ∈ Bear.rolls) (m : Plays s d) :
    let f := pay _ x
    let best := next (terms (unitRoll j)) s c d (play j s c d)
    let other := next (terms (unitRoll j)) s c d m
    if s.2.1 then f best ≤ f other else f other ≤ f best := by
  have eq : (pay (layout Rights) (embed (solve j)) (s:=s) (r:=d)) =
      pay (layout Rights) x (s:=s) (r:=d) := by
    funext l
    unfold pay
    cases h : l.target with
    | inl z => rfl
    | inr t =>
      have live := s.1.property.2.2
      have step := decreases s.1.property.1 a
        (Classical.byContradiction (fun no => live (.inl no)))
        (Classical.byContradiction (fun no => live (.inr no)))
        (pips d hd).1 (pips d hd).2 (l.legal hd)
      have sep : apart t.1.val := by
        change apart ((layout Rights).board t)
        rw [l.follows t h]; exact step.2
      exact exact_solve j hx t sep
  have h := Strategy.best_checker (unitRoll j) (solve j) s c d m
  dsimp only at h
  rw [eq] at h
  exact h

def stay (s : Node) := step (unitRoll j) (solve j) s
def accept (s : Node) := 2 * stay j (afterTake s)
def drop (s : Node) : ℚ := if s.2.1 then -1 else 1
def pass (s : Node) : Bool := if s.2.1 then decide (accept j s ≤ drop s)
                              else decide (drop s ≤ accept j s)
def price (s : Node) : ℚ := if pass j s then drop s else accept j s
def double (s : Node) : Bool := decide (mayOffer s) &&
  if s.2.1 then decide (price j s < stay j s) else decide (stay j s < price j s)

theorem reply_optimal {x : Node → ℝ} (hx : F j x = x) (s : Node) (a : apart s.1.val) :
    (price j s : ℝ) = if s.2.1 then max (-1) (2 * R j x (afterTake s))
                      else min 1 (2 * R j x (afterTake s)) := by
  have eq : (accept j s : ℝ) = 2 * R j x (afterTake s) := by
    rw [accept,Rat.cast_mul,Rat.cast_ofNat]
    exact congrArg ((2:ℝ) * ·) (exact_roll j hx (afterTake s) a)
  rw [← eq]
  cases t : s.2.1
  · simp only [price,pass,drop,t,Bool.false_eq_true,if_false,decide_eq_true_eq]
    split
    · rename_i h; rw [min_eq_left (by exact_mod_cast h),Rat.cast_one]
    · rename_i h; rw [min_eq_right (by exact_mod_cast le_of_not_ge h)]
  · simp only [price,pass,drop,t,if_true,decide_eq_true_eq]
    split
    · rename_i h; rw [max_eq_left (by exact_mod_cast h),Rat.cast_neg,Rat.cast_one]
    · rename_i h; rw [max_eq_right (by exact_mod_cast le_of_not_ge h)]

theorem cube_optimal {x : Node → ℝ} (hx : F j x = x) (s : Node) (a : apart s.1.val) :
    ((if double j s then price j s else stay j s : ℚ) : ℝ) = x s := by
  have eq : (stay j s : ℝ) = R j x s := exact_roll j hx s a
  calc
    _ = F j x s := by
      unfold F
      by_cases h : mayOffer s
      · rw [if_pos h,← eq]
        have answer := reply_optimal j hx s a
        cases t : s.2.1 <;> simp only [double,h,t,Bool.false_eq_true,if_true,if_false,
          decide_true,Bool.true_and,decide_eq_true_eq] at answer ⊢ <;> rw [← answer]
        · split
          · rename_i p; rw [max_eq_right (by exact_mod_cast p.le)]
          · rename_i p; rw [max_eq_left (by exact_mod_cast le_of_not_gt p)]
        · split
          · rename_i p; rw [min_eq_right (by exact_mod_cast p.le)]
          · rename_i p; rw [min_eq_left (by exact_mod_cast le_of_not_gt p)]
      · simp [double,h,eq]
    _ = _ := congrFun hx s

#print axioms extrema_agree
#print axioms exact_solve
#print axioms exact_roll
#print axioms checker_optimal
#print axioms reply_optimal
#print axioms cube_optimal
end DoubleSix.OpenRace
