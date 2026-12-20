import DoubleSix.TiltUnit

/-! Perturb both the proposed state prices and the loss multiplier
by the same rational-linear projection. Rational terminal factors are
not perturbed. Thus the local order of every active branch is preserved. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Rational DoubleSix.Germ
open Filter Topology

variable (p : Projection) (r : ℝ) (v : Vector)

theorem scale_rat {x : ℝ} (q : RatValue x) : lift p (r*x) = lift p r * x := by
  obtain ⟨z,rfl⟩ := q
  have eq : r*z = z • r := by rw [Rat.smul_def,mul_comm]
  rw [eq,lift,lift,map_smul,smul_eq_mul,Rat.cast_mul,mul_comm]

theorem stable_product {x : ℝ} (q : RatValue x) :
    Stable p (r*x) (fun t => along p r t*x) := by
  apply Eventually.of_forall
  intro t
  simp only [along,scale_rat p r q]
  ring

theorem stable_action (s : Node) (d : Roll) :
    Stable p (action r v s d) (fun t => action (along p r t) (path p v t) s d) := by
  have h : All (fun z => scores z.target) (Full.choices basic s s.2.2 d) :=
    valid_rolling (unitRoll false) s s.2.2 d
  refine fold_stable _ _ (fun t => cash (along p r t) (path p v t)) h ?_
  intro z valid
  unfold cash
  dsimp only
  cases e : z.target with
  | inl x =>
    have q := valid x e
    simp only [Sum.elim_inl]
    by_cases on : s.2.1=true
    · simp only [on,if_true]
      exact stable_product p r q
    simp only [on,if_false]
    exact number p q
  | inr t => exact Eventually.of_forall fun _ => rfl

theorem stable_rolled (s : Node) :
    Stable p (rolled r v s) (fun t => rolled (along p r t) (path p v t) s) :=
  (Germ.list Bear.rolls (action r v s) (fun t => action (along p r t) (path p v t) s)
    (stable_action p r v s)).divide

theorem stable_opening :
    Stable p (opening r v) (fun t => opening (along p r t) (path p v t)) := by
  have aux {x : ℝ} {f : ℝ → ℝ} (a : Stable p x f) :
      Stable p (x/30) (fun t => f t / 30) := by
    have eq : lift p (x/30) = lift p x / 30 := by
      simpa using lift_sum p (fun _ => x) 30 [(0,0)]
    filter_upwards [a] with t h
    rw [h,along,along,eq]
    ring
  exact aux (Germ.list Cube.opening (fun d => action r v (toss d) d)
    (fun t d => action (along p r t) (path p v t) (toss d) d)
    (fun d => stable_action p r v _ d))

theorem stable_update (s : Node) :
    Stable p (update r v s) (fun t => update (along p r t) (path p v t) s) := by
  have a := stable_rolled p r v s
  have b := (stable_rolled p r v (afterTake s)).twice
  unfold update
  by_cases h : mayOffer s
  · simp only [h,if_true]
    by_cases z : s.2.1=true
    · simp only [z,if_true]
      have neg : Stable p (-r) (fun t => -(along p r t)) := by
        simpa only [mul_neg_one] using stable_product p r (x:=-1) ⟨-1,by norm_num⟩
      exact a.min (neg.max b)
    simp only [z,if_false]
    exact a.max ((number p (x:=1) ⟨1,by norm_num⟩).min b)
  simp only [h,if_false]
  exact a

#print axioms stable_update
#print axioms stable_opening
end DoubleSix.Tilt
