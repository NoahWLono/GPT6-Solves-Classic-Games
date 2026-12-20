import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted comparisons between two copies of a game with opposite
rollers. The first cube is controlled by the minimizing side. Whenever
the maximizing player offers in the second copy, the minimizing player
can match the offer in the first, or refrain at the final level. -/
namespace DoubleSix.Stakes

abbrev Curve := ℕ → ℝ

structure Range (g l : Curve) (s r : ℕ) (x y z : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  bound : 0 ≤ z
  points : ∀ f : ℕ, 1 ≤ f → f ≤ 3 →
    x*g (s*f) + y*l (r*f) ≤ z ∧ x*l (s*f) + y*g (r*f) ≤ z

/-- At a rise, t of the weight y is assigned to taking in the second
game, with the balance assigned to a pass. After two takes the roles of
the games reverse. A missing match offer at a sufficient stake has only
zero-priced losses. At a stop one game stays at the current stake. -/
inductive Plan (g l : Curve) : ℕ → ℝ → ℝ → ℝ → Prop
  | rise {s : ℕ} {x y z t : ℝ}
      (now : Range g l s s x y z) (share : t ≤ y)
      (dead : 1 < s → Range g (fun _ => 0) s (2*s) x y z)
      (paid : Plan g l (2*s) t x (z - (y-t)*g s)) :
      Plan g l s x y z
  | stop {s : ℕ} {x y z t : ℝ} (live : 1 < s)
      (now : Range g l s s x y z) (share : t ≤ y)
      (paid : Range g l s (2*s) x t (z - (y-t)*g s)) :
      Plan g l s x y z

  /-- Allocate part of the coefficients to an unequal-stake comparison
  and carry the remainder to the next matched stake. At center the
  first cube would not be frozen. -/
  | blend {s : ℕ} {x y z a b u v : ℝ} (live : 1 < s)
      (now : Range g l s s x y z) (dead : Range g (fun _ => 0) s (2*s) x y z)
      (left : Range g l s (2*s) (x-b) (y-a) u)
      (right : Plan g l (2*s) a b v) (cost : u+v ≤ z) :
      Plan g l s x y z

variable {g l u v : Curve} {s r : ℕ} {x y z t h b : ℝ}

theorem Plan.here (p : Plan g l s x y z) : Range g l s s x y z := by
  cases p with
  | rise a _ _ _ => exact a
  | stop _ a _ _ => exact a
  | blend _ a _ _ _ _ => exact a

theorem Range.scale (a : Range g l s r x y z) (pos : 0 < s) (pr : 0 < r)
    (hp : 0 ≤ h) (gb : ∀ j, 0 < j → u j ≤ h*g j) (lb : ∀ j, 0 < j → v j ≤ h*l j)
    (e : h*z ≤ b) : Range u v s r x y b := by
  refine ⟨a.left,a.right,(mul_nonneg hp a.bound).trans e,?_⟩
  intro f lo hi
  have i := Nat.mul_pos pos lo
  have j := Nat.mul_pos pr lo
  obtain ⟨m,n⟩ := a.points f lo hi
  constructor
  · refine (add_le_add (mul_le_mul_of_nonneg_left (gb _ i) a.left)
      (mul_le_mul_of_nonneg_left (lb _ j) a.right)).trans ?_
    rw [mul_left_comm x,mul_left_comm y,← mul_add]
    exact (mul_le_mul_of_nonneg_left m hp).trans e
  refine (add_le_add (mul_le_mul_of_nonneg_left (lb _ i) a.left)
      (mul_le_mul_of_nonneg_left (gb _ j) a.right)).trans ?_
  rw [mul_left_comm x,mul_left_comm y,← mul_add]
  exact (mul_le_mul_of_nonneg_left n hp).trans e

theorem Plan.scale (a : Plan g l s x y z) (pos : 0 < s)
    (hp : 0 ≤ h) (gb : ∀ j, 0 < j → u j ≤ h*g j) (lb : ∀ j, 0 < j → v j ≤ h*l j)
    (e : h*z ≤ b) : Plan u v s x y b := by
  have step (s : ℕ) (ps : 0 < s) (z b y t : ℝ) (sh : t ≤ y) (hr : h*z ≤ b) :
      h*(z-(y-t)*g s) ≤ b-(y-t)*u s := by
    rw [mul_sub,mul_left_comm h (y-t)]
    exact sub_le_sub hr (mul_le_mul_of_nonneg_left (gb s ps) (sub_nonneg.mpr sh))
  induction a generalizing b with
  | @rise s x y z t now share dead paid ih =>
    refine Plan.rise (now.scale pos pos hp gb lb e) share ?_
      (ih (by omega) (step s pos z _ _ _ share e))
    intro large
    exact (dead large).scale pos (by omega) hp gb (by intros; simp) e
  | @stop s x y z t live now share paid =>
    exact Plan.stop live (now.scale pos pos hp gb lb e) share
      (paid.scale pos (by omega) hp gb lb (step _ pos _ _ _ _ share e))

  | @blend s x y z a c i j live now dead left right cost ih =>
    refine Plan.blend live (now.scale pos pos hp gb lb e)
      (dead.scale pos (by omega) hp gb (by intros; simp) e)
      (left.scale pos (by omega) hp gb lb le_rfl) (ih (by omega) le_rfl) ?_
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left cost hp).trans e

theorem Range.times (r0 : Range g l s r x y z) (pos : 0 ≤ h) :
    Range g l s r (h*x) (h*y) (h*z) := by
  refine ⟨mul_nonneg pos r0.left,mul_nonneg pos r0.right,mul_nonneg pos r0.bound,?_⟩
  intro f lo hi
  obtain ⟨a,b⟩ := r0.points f lo hi
  constructor <;> rw [mul_assoc,mul_assoc,← mul_add]
  · exact mul_le_mul_of_nonneg_left a pos
  exact mul_le_mul_of_nonneg_left b pos

theorem Plan.times (p : Plan g l s x y z) (pos : 0 ≤ h) :
    Plan g l s (h*x) (h*y) (h*z) := by
  induction p with
  | rise now share dead paid ih =>
    refine Plan.rise (now.times pos) (mul_le_mul_of_nonneg_left share pos)
      (fun a => (dead a).times pos) ?_
    rwa [← mul_sub,mul_assoc,← mul_sub]
  | stop live now share paid =>
    refine Plan.stop live (now.times pos) (mul_le_mul_of_nonneg_left share pos) ?_
    rw [← mul_sub,mul_assoc,← mul_sub]
    exact paid.times pos
  | blend live now dead left right cost ih =>
    have q := left.times pos
    rw [mul_sub,mul_sub] at q
    exact Plan.blend live (now.times pos) (dead.times pos) q ih
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left cost pos)

theorem Plan.weaken (p : Plan g l s x y z) (pos : 0 < s) (e : z ≤ b) :
    Plan g l s x y b :=
  p.scale pos zero_le_one (by intros; simp) (by intros; simp) (by simpa using e)

theorem average_response {a g p d : ℝ} (ht : 0 ≤ t) (share : t ≤ y)
    (pay : a + t*d ≤ z - (y-t)*g) (replies : p ≤ g ∧ p ≤ d) :
    a + y*p ≤ z := by
  have u := mul_le_mul_of_nonneg_left replies.1 (sub_nonneg.mpr share)
  have w := mul_le_mul_of_nonneg_left replies.2 ht
  linarith only [u,w,pay]

theorem roll_offer {a c d e : ℝ}
    (r : x*a + y*c ≤ z) (q : x*a + y*min d e ≤ z) :
    x*a + y*max c (min d e) ≤ z := by
  rcases le_total c (min d e) with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem both_offer {a b c d e f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (r : x*a + y*c ≤ z) (drop : x*b + y*d ≤ z) (take : x*f + y*min d e ≤ z) :
    x*min a (max b f) + y*max c (min d e) ≤ z := by
  apply roll_offer
  · exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) _) r
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hx) _) ?_
  rcases le_total b f with q|q
  · rwa [max_eq_right q]
  rw [max_eq_left q]
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hy) _) drop

#print axioms Plan.scale
#print axioms Plan.times
#print axioms both_offer
end DoubleSix.Stakes
