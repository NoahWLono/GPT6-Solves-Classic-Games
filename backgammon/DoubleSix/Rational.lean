import DoubleSix.Initial
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Project a *frozen* greedy strategy pair, never a maximum or minimum, to
the rationals. The linear projection need not respect order or limits.
Uniqueness of the projected pair's Bellman equation forces its real value
to have been rational already.
-/
namespace DoubleSix.Rational
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Bear (rolls)
def RatValue (z : ℝ) := ∃ q : ℚ, (q : ℝ) = z

structure Projection where
  f : ℝ →ₗ[ℚ] ℚ
  on_rat : ∀ q : ℚ, f q = q

theorem exists_projection : Nonempty Projection := by
  let i : ℚ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ)
  have inj : Function.Injective i := by
    intro x y e
    exact Rat.cast_injective (e : (x:ℝ)=(y:ℝ))
  obtain ⟨f,h⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨f,fun q => LinearMap.congr_fun h q⟩

variable (p : Projection)
noncomputable def lift (x : ℝ) : ℝ := p.f x

theorem lift_rat {x : ℝ} (h : RatValue x) : lift p x = x := by
  obtain ⟨q,rfl⟩ := h
  simp [lift,p.on_rat]

theorem lift_sum (f : Roll → ℝ) (d : ℚ) (l : List Roll) :
    lift p ((l.map f).sum / (d:ℝ)) = (l.map fun r => lift p (f r)).sum / (d:ℝ) := by
  have sum : lift p (l.map f).sum = (l.map fun r => lift p (f r)).sum := by
    induction l with
    | nil => simp [lift]
    | cons r l ih => simp only [List.map_cons,List.sum_cons, lift, map_add, Rat.cast_add] at *; rw [ih]
  have scale (x : ℝ) : lift p (x / (d:ℝ)) = lift p x / (d:ℝ) := by
    have eq : x / (d:ℝ) = (d⁻¹:ℚ) • x := by
      rw [Rat.smul_def,Rat.cast_inv,div_eq_mul_inv,mul_comm]
    rw [eq,lift,lift,map_smul,smul_eq_mul,Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv,mul_comm]
  rw [scale,sum]

variable {X : Type}
def All (P : X → Prop) : Choice X → Prop
| .leaf x => P x
| .high a b => All P a ∧ All P b
| .low a b => All P a ∧ All P b

theorem picked {P : X → Prop} (a b : Select X) {t : Choice X} (h : All P t) :
    P (pick a b t) := by
  induction t with
  | leaf _ => exact h
  | high _ _ left right | low _ _ left right =>
    rw [pick]
    split
    · exact left h.1
    · exact right h.2

def scores (x : ℝ ⊕ X) := ∀ z, x = .inl z → RatValue z
variable {S : Type} (G : Layout S)

def validPlan {s : S} : Plan G s → Prop
| .inl z => RatValue z
| .inr t => ∀ r, All (fun a => scores a.target) (t r)

def validResolution {s : S} : Resolved G s → Prop
| .inl z => RatValue z
| .inr a => ∀ r, scores (a r).target

def validGame (g : Game G) := ∀ s, All (validPlan G) (g s)

theorem resolved_ok {g : Game G} (v : validGame G g) (a b : Policy G) (s : S) :
    validResolution G (resolve G g a b s) := by
  have h := picked (a.pre s) (b.pre s) (v s)
  unfold resolve
  cases eq : pick (a.pre s) (b.pre s) (g s) with
  | inl x => rw [eq] at h; exact h
  | inr t =>
    rw [eq] at h
    exact fun r => picked _ _ (h r)

theorem expect_lift (u : S → ℝ) {s : S} {a : Resolved G s}
    (ok : validResolution G a) :
    expect G (lift p ∘ u) a = lift p (expect G u a) := by
  cases a with
  | inl z => exact (lift_rat p ok).symm
  | inr a =>
    have eq (r : Roll) : pay G (lift p ∘ u) (a r) = lift p (pay G u (a r)) := by
      unfold pay
      cases h : (a r).target with
      | inr t => rfl
      | inl z => exact (lift_rat p (ok r z h)).symm
    simp only [expect,Sum.elim_inr,mean,eq]
    simpa using (lift_sum p (fun r => pay G u (a r)) 36 rolls).symm

theorem rational_value [Fintype S] (g : Game G) (hg : validGame G g) (s : S) :
    RatValue (value G g s) := by
  obtain ⟨p⟩ := exists_projection
  let v := value G g
  let a := optimal G v true
  let b := optimal G v false
  let game' := pairGame G g a b
  have fixed : T G game' v = v :=
    funext fun t => le_antisymm (low_step G g a b rfl t) (high_step G g a b rfl t)
  have projected : T G game' (lift p ∘ v) = lift p ∘ v := by
    funext t
    have h := congrFun fixed t
    unfold game' at h ⊢
    rw [resolved_game] at h ⊢
    exact (expect_lift p G v (resolved_ok G hg a b t)).trans (congrArg (lift p) h)
  have same := (unique G game').unique projected fixed
  exact ⟨p.f (v s),congrFun same s⟩

#print axioms rational_value
end DoubleSix.Rational

namespace DoubleSix.Rational
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Executable

theorem tree_all {X : Type} (P : X → Prop) (p : Bool) (x : X) (l : List X)
    (base : P x) (all : ∀ y ∈ l, P y) : All P (tree p x l) := by
  induction l with
  | nil => exact base
  | cons a l ih =>
    have head := all _ List.mem_cons_self
    have rest := ih (fun y m => all y (List.mem_cons_of_mem _ m))
    rw [tree]
    split <;> exact ⟨head,rest⟩

variable {C : Type} (r : Rewards C)
theorem terminal (s : State C) (c : C) (d : Roll) (t : Plays s d) :
    scores (next (terms r) s c d t).target := by
  intro z
  by_cases h : finished t.val.2.swap
  · simp only [next,h,dif_pos,Sum.inl.injEq]
    intro e
    exact ⟨r.win _ _ _,e⟩
  · simp [next,h]

theorem valid_rolling (s : State C) (c : C) :
    validPlan _ (s:=s) (Sum.inr (choices (terms r) s c)) := by
  intro d
  unfold choices
  apply tree_all
  · exact terminal _ _ _ _ _
  · intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact terminal _ _ _ _ t

theorem valid_terms : validGame _ (game (terms r)) := by
  intro s
  have roll := valid_rolling r s s.2.2
  have take := valid_rolling r s ((terms r).accepted s.2.1 s.2.2)
  have pass : RatValue ((terms r).pass s.2.1 s.2.2) := ⟨_,rfl⟩
  unfold game
  dsimp only
  split
  · split <;> exact ⟨roll,pass,take⟩
  · exact roll

theorem rational_vector [Fintype C] : ∃ f : Vector C, embed f = value _ (game (terms r)) := by
  let h := fun s => rational_value _ _ (valid_terms r) s
  exact ⟨fun s => Classical.choose (h s),funext fun s => Classical.choose_spec (h s)⟩

#print axioms rational_vector
end DoubleSix.Rational
