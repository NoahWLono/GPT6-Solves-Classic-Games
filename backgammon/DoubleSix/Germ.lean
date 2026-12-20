import DoubleSix.Personal
import DoubleSix.Rational

/-! Extremal normalized solutions are rational, even when a frozen
pair is singular. Perturb along a rational-linear projection. Every
strict comparison survives locally and ties stay tied identically. -/
namespace DoubleSix.Germ
open DoubleSix.Rational DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited
open DoubleSix.Executable (terms)
open Filter Topology Function

variable (p : Projection)
noncomputable def along (x t : ℝ) := x + t * (lift p x - x)
def Stable (x : ℝ) (f : ℝ → ℝ) := ∀ᶠ t in 𝓝 0, f t = along p x t

theorem tends (x : ℝ) : Tendsto (along p x) (𝓝 0) (𝓝 x) := by
  have h : Continuous (along p x) := by unfold along; fun_prop
  simpa [along] using h.tendsto 0

theorem respects {x y : ℝ} (h : x ≤ y) : ∀ᶠ t in 𝓝 0, along p x t ≤ along p y t := by
  rcases lt_or_eq_of_le h with lt|rfl
  · exact ((tends p x).eventually_lt (tends p y) lt).mono fun _ e => e.le
  · exact Eventually.of_forall fun _ => le_rfl

variable {p} {x y : ℝ} {f g : ℝ → ℝ}

theorem number (p : Projection) (h : RatValue x) : Stable p x (fun _ => x) := by
  exact Eventually.of_forall fun _ => by simp [along,lift_rat p h]

theorem Stable.plus (a : Stable p x f) (b : Stable p y g) :
    Stable p (x+y) (fun t => f t + g t) := by
  filter_upwards [a,b] with t u v
  rw [u,v]
  simp only [along,lift,map_add,Rat.cast_add]
  ring

theorem Stable.twice (a : Stable p x f) : Stable p (2*x) (fun t => 2*f t) := by
  simpa only [two_mul] using a.plus a

theorem Stable.max (a : Stable p x f) (b : Stable p y g) :
    Stable p (max x y) (fun t => max (f t) (g t)) := by
  rcases le_total x y with h|h
  · filter_upwards [a,b,respects p h] with t u v w
    rw [u,v,max_eq_right w,max_eq_right h]
  · filter_upwards [a,b,respects p h] with t u v w
    rw [u,v,max_eq_left w,max_eq_left h]

theorem Stable.min (a : Stable p x f) (b : Stable p y g) :
    Stable p (min x y) (fun t => min (f t) (g t)) := by
  rcases le_total x y with h|h
  · filter_upwards [a,b,respects p h] with t u v w
    rw [u,v,min_eq_left w,min_eq_left h]
  · filter_upwards [a,b,respects p h] with t u v w
    rw [u,v,min_eq_right w,min_eq_right h]

theorem Stable.divide (a : Stable p x f) : Stable p (x/36) (fun t => f t / 36) := by
  have eq : lift p (x/36) = lift p x / 36 := by
    simpa using lift_sum p (fun _ => x) 36 [(0,0)]
  filter_upwards [a] with t h
  rw [h,along,along,eq]
  ring

theorem list {X : Type} (l : List X) (f : X → ℝ) (g : ℝ → X → ℝ)
    (h : ∀ z, Stable p (f z) (fun t => g t z)) :
    Stable p (l.map f).sum (fun t => (l.map (g t)).sum) := by
  induction l with
  | nil => exact number p ⟨0,by norm_num⟩
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons] using (h a).plus ih

theorem fold_stable {X : Type} (a : Choice X) (f : X → ℝ) (g : ℝ → X → ℝ)
    {P : X → Prop} (valid : All P a)
    (h : ∀ z, P z → Stable p (f z) (fun t => g t z)) :
    Stable p (fold f a) (fun t => fold (g t) a) := by
  induction a with
  | leaf z => exact h z valid
  | high _ _ left right =>
    simpa only [fold] using (left valid.1).max (right valid.2)
  | low _ _ left right =>
    simpa only [fold] using (left valid.1).min (right valid.2)

variable (p : Projection) (j : Bool) (v : Node → ℝ)

noncomputable def path (t : ℝ) (s : Node) := along p (v s) t

theorem stable_roll (s : Node) :
    Stable p (R j v s) (fun t => R j (path p v t) s) := by
  let actions := choices (terms (unitRoll j)) s s.2.2
  have valid : ∀ d, All (fun a => scores a.target) (actions d) :=
    valid_rolling (unitRoll j) s s.2.2
  have hg (d : Rules.Roll) : Stable p (fold (pay _ v) (actions d))
      (fun t => fold (pay _ (path p v t)) (actions d)) := by
    refine fold_stable _ _ (fun t => pay _ (path p v t)) (valid d) ?_
    intro z hz
    unfold pay
    dsimp only
    cases h : z.target with
    | inl w => exact number _ (hz w h)
    | inr a => exact Eventually.of_forall (fun _ => rfl)
  exact (list Bear.rolls (fun d => fold (pay _ v) (actions d))
    (fun t d => fold (pay _ (path p v t)) (actions d)) hg).divide

theorem stable_operator (s : Node) :
    Stable p (F j v s) (fun t => F j (path p v t) s) := by
  have a := stable_roll p j v s
  have b := (stable_roll p j v (afterTake s)).twice
  unfold F
  by_cases h : mayOffer s
  · simp only [h,if_true]
    by_cases z : s.2.1 = true
    · simp only [z,if_true]
      exact a.min ((number p (x:=-1) ⟨-1,by norm_num⟩).max b)
    · simp only [z,if_false]
      exact a.max ((number p (x:=1) ⟨1,by norm_num⟩).min b)
  · simp only [h,if_false]
    exact a

theorem fixed (eq : F j v = v) :
    ∀ᶠ t in 𝓝 0, F j (path p v t) = path p v t := by
  have h : ∀ᶠ t in 𝓝 0, ∀ s, F j (path p v t) s = along p (F j v s) t :=
    eventually_all.mpr (stable_operator p j v)
  rw [eq] at h
  exact h.mono fun _ a => funext a

#print axioms fixed
end DoubleSix.Germ

namespace DoubleSix.Germ
open DoubleSix.Rational DoubleSix.Unlimited Filter Topology Set

theorem extreme_rat (j : Bool) (v : Node → ℝ)
    (ext : IsLeast {x | F j x = x} v ∨ IsGreatest {x | F j x = x} v) (s : Node) :
    RatValue (v s) := by
  obtain ⟨p⟩ := exists_projection
  have eq : F j v = v := ext.elim (fun h => h.1) (fun h => h.1)
  obtain ⟨a,b,h,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp (fixed p j v eq)
  have left : F j (path p v (a/2)) = path p v (a/2) :=
    all (show a/2 ∈ Ioo a b from ⟨by linarith [h.1],by linarith [h.1,h.2]⟩)
  have right : F j (path p v (b/2)) = path p v (b/2) :=
    all (show b/2 ∈ Ioo a b from ⟨by linarith [h.1,h.2],by linarith [h.2]⟩)
  refine ⟨p.f (v s),?_⟩
  change lift p (v s) = v s
  rcases ext with low|high
  · have l := low.2 left s
    have r := low.2 right s
    unfold path along at l r
    rcases lt_trichotomy (lift p (v s)) (v s) with less|equal|more
    · linarith [mul_neg_of_pos_of_neg h.2 (sub_neg.mpr less)]
    · exact equal
    · linarith [mul_neg_of_neg_of_pos h.1 (sub_pos.mpr more)]
  · have l := high.2 left s
    have r := high.2 right s
    unfold path along at l r
    rcases lt_trichotomy (lift p (v s)) (v s) with less|equal|more
    · linarith [mul_pos_of_neg_of_neg h.1 (sub_neg.mpr less)]
    · exact equal
    · linarith [mul_pos h.2 (sub_pos.mpr more)]

theorem rational_extrema (j : Bool) :
    ∃ a b : Node → ℝ,
      IsLeast {x | F j x = x} a ∧ IsGreatest {x | F j x = x} b ∧
      (∀ s, RatValue (a s) ∧ RatValue (b s)) ∧
      IsLUB (range (Personal.normalized false j)) a ∧
      IsGLB (range (Personal.normalized true j)) b := by
  obtain ⟨a,b,l,h,A,B,_⟩ := Personal.union_values j
  exact ⟨a,b,l,h,fun s => ⟨extreme_rat _ _ (.inl l) s,extreme_rat _ _ (.inr h) s⟩,A,B⟩

#print axioms rational_extrema
end DoubleSix.Germ
