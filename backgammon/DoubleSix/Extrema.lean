import DoubleSix.Initial

/-! Extremal solutions of the normalized, *unlimited* money equations.
This result does not assert uniqueness or payoff integrability. -/
namespace DoubleSix.Extrema
open Filter Topology Set Function

variable {X : Type} (F : (X → ℝ) → X → ℝ) (l u : X → ℝ)

structure Envelope (a b : X → ℝ) : Prop where
  lower : Tendsto (fun n => F^[n] l) atTop (𝓝 a)
  upper : Tendsto (fun n => F^[n] u) atTop (𝓝 b)
  lowEq : F a = a
  highEq : F b = b
  ordered : l ≤ a ∧ a ≤ b ∧ b ≤ u
  covers : ∀ x, l ≤ x → x ≤ u → F x = x → a ≤ x ∧ x ≤ b

theorem bounds (m : Monotone F) (c : Continuous F) (init : l ≤ u)
    (lo : l ≤ F l) (hi : F u ≤ u) : ∃ a b, Envelope F l u a b := by
  have inc := m.monotone_iterate_of_le_map lo
  have dec := m.antitone_iterate_of_map_le hi
  have ord (n : ℕ) := m.iterate n init
  have L (n : ℕ) : l ≤ F^[n] l := inc (Nat.zero_le n)
  have U (n : ℕ) : F^[n] u ≤ u := dec (Nat.zero_le n)
  let a (s : X) := ⨆ n : ℕ, F^[n] l s
  let b (s : X) := ⨅ n : ℕ, F^[n] u s
  have al : Tendsto (fun n => F^[n] l) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro s
    apply tendsto_atTop_ciSup (fun _ _ h => inc h s)
    exact ⟨u s,by rintro _ ⟨i,rfl⟩;exact ((ord i).trans (U i)) s⟩
  have bu : Tendsto (fun n => F^[n] u) atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro s
    apply tendsto_atTop_ciInf (fun _ _ h => dec h s)
    exact ⟨l s,by rintro _ ⟨i,rfl⟩;exact ((L i).trans (ord i)) s⟩
  refine ⟨a,b,al,bu,isFixedPt_of_tendsto_iterate al c.continuousAt,
    isFixedPt_of_tendsto_iterate bu c.continuousAt,?_,?_⟩
  · exact ⟨ge_of_tendsto al (Eventually.of_forall L),
      le_of_tendsto_of_tendsto al bu (Eventually.of_forall ord),
      le_of_tendsto bu (Eventually.of_forall U)⟩
  · intro x hx hy fx
    have eq (n : ℕ) : F^[n] x = x := IsFixedPt.iterate fx n
    constructor
    · exact le_of_tendsto al (Eventually.of_forall fun n => (m.iterate n hx).trans (eq n).le)
    · exact ge_of_tendsto bu (Eventually.of_forall fun n => (eq n).ge.trans (m.iterate n hy))

end DoubleSix.Extrema

namespace DoubleSix.Unlimited
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Executable

abbrev Rights := Option Bool
abbrev Node := State Rights

def unitRoll (j : Bool) : Rewards Rights where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win t c l :=
    let k := Cube.factor l j ⟨if c.isSome then 1 else 0,c⟩
    if t then -(k:ℚ) else k

theorem unit_bound (j : Bool) : Bounded (unitRoll j) (-3) 3 := by
  constructor
  · intro t c; simp [unitRoll]
  · intro t c l
    simp only [unitRoll,Cube.factor]
    split_ifs <;> norm_num

noncomputable def R (j : Bool) := T _ (game (terms (unitRoll j)))

theorem continuous_R (j : Bool) : Continuous (R j) := by
  suffices LipschitzWith 1 (R j) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro s
  obtain ⟨p,h,le⟩ := dependence _ (game (terms (unitRoll j))) x y 1 s
  rw [Real.dist_eq]
  exact le.trans (mul_le_of_le_one_right dist_nonneg (survival_unit h).2)

def afterTake (s : Node) : Node := (s.1,s.2.1,some (!s.2.1))
def mayOffer (s : Node) := s.2.2 = none ∨ s.2.2 = some s.2.1
instance (s : Node) : Decidable (mayOffer s) := by unfold mayOffer; infer_instance

noncomputable def F (j : Bool) (x : Node → ℝ) (s : Node) :=
  if mayOffer s then
    if s.2.1 then min (R j x s) (max (-1) (2 * R j x (afterTake s)))
    else max (R j x s) (min 1 (2 * R j x (afterTake s)))
  else R j x s

theorem monotone (j : Bool) : Monotone (F j) := by
  intro x y h s
  have ord : R j x ≤ R j y := mono _ _ h
  have mul := mul_le_mul_of_nonneg_left (ord (afterTake s)) (by norm_num : (0:ℝ) ≤ 2)
  unfold F
  split
  · split
    · exact min_le_min (ord s) (max_le_max le_rfl mul)
    · exact max_le_max (ord s) (min_le_min le_rfl mul)
  · exact ord s

theorem continuous (j : Bool) : Continuous (F j) := by
  apply continuous_pi
  intro s
  have a := (continuous_apply s).comp (continuous_R j)
  have b := (continuous_apply (afterTake s)).comp (continuous_R j)
  unfold F
  by_cases offer : mayOffer s
  · simp only [offer, if_true]
    by_cases t : s.2.1 = true
    · simp only [t,if_true]
      exact a.min (continuous_const.max (continuous_const.mul b))
    · simp only [t,if_false]
      exact a.max (continuous_const.min (continuous_const.mul b))
  · simp only [offer,if_false]; exact a

theorem normalized_extrema (j : Bool) :
    ∃ a b, Extrema.Envelope (F j) (fun _ => -3) (fun _ => 3) a b := by
  have bd := initial_pair _ (unit_bound j) (by norm_num)
  norm_num at bd
  apply Extrema.bounds _ _ _ (monotone j) (continuous j) (by intro s; norm_num)
  · intro s
    have h : -3 ≤ R j (fun _ => -3) s := bd.1 s
    unfold F
    split
    · split
      · exact le_min h (le_max_of_le_left (by norm_num))
      · exact le_max_of_le_left h
    · exact h
  · intro s
    have h : R j (fun _ => 3) s ≤ 3 := bd.2 s
    unfold F
    split
    · split
      · exact min_le_of_left_le h
      · exact max_le h (min_le_of_left_le (by norm_num))
    · exact h

#print axioms normalized_extrema
end DoubleSix.Unlimited
