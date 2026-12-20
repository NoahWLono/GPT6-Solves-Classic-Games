import DoubleSix.Compact

/-! Exchange the fixed player identities. Board coordinates already follow
the roller, so the board itself stays put. Utilities reverse sign. -/
namespace DoubleSix.Exchange
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Transport
open DoubleSix.Bear (rolls)

variable {C : Type}
structure Dual (r t : Terms C) (u : C → C) : Prop where
  allowed (p c) : r.canOffer p c = t.canOffer (!p) (u c)
  taken (p c) : u (r.accepted p c) = t.accepted (!p) (u c)
  passed (p c) : r.pass p c = -t.pass (!p) (u c)
  won (p c l) : r.win p c l = -t.win (!p) (u c) l

def reflect (u : C → C) (x : State C → ℝ) (s : State C) : ℝ :=
  -x (s.1,!s.2.1,u s.2.2)

variable {r t : Terms C} {u : C → C} (h : Dual r t u)

theorem sum_neg {X : Type} (l : List X) (f g : X → ℝ)
    (e : ∀ a ∈ l, f a = -g a) : (l.map f).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have m := e a List.mem_cons_self
    have w := ih (fun y hy => e y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,m,w]
    ring

theorem negative_max (x y : ℝ) : max (-x) (-y) = -min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
  · rw [min_eq_right h,max_eq_right (neg_le_neg h)]

theorem negative_min (x y : ℝ) : min (-x) (-y) = -max x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h,min_eq_left (neg_le_neg h)]

include h
theorem same_leaf (x : State C → ℝ) (b : Position) (p : Bool) (c : C) (d e : Roll)
    (m : ∀ z, z ∈ moves b.val d.1 d.2 ↔ z ∈ moves b.val e.1 e.2)
    (a : Plays (b,p,c) d) :
    pay _ (reflect u x) (next r (b,p,c) c d a) =
      -pay _ x (next t (b,!p,u c) (u c) e ⟨a.val,(m _).mp a.property⟩) := by
  by_cases endgame : finished a.val.2.swap
  · simp only [next,endgame,dif_pos,pay,Sum.elim_inl,id]
    exact h.won _ _ _
  · simp only [next,dif_neg endgame,pay,Sum.elim_inr,reflect]

theorem optimal_roll (x : State C → ℝ) (b : Position) (p : Bool) (c : C) (d e : Roll)
    (m : ∀ z, z ∈ moves b.val d.1 d.2 ↔ z ∈ moves b.val e.1 e.2) :
    fold (pay _ (reflect u x)) (choices r (b,p,c) c d) =
      -fold (pay _ x) (choices t (b,!p,u c) (u c) e) := by
  obtain ⟨⟨a,ea⟩,left⟩ := all_actions r (b,p,c) c d (pay _ (reflect u x))
  obtain ⟨⟨v,ev⟩,right⟩ := all_actions t (b,!p,u c) (u c) e (pay _ x)
  have g := right ⟨a.val,(m _).mp a.property⟩
  have l := left ⟨v.val,(m _).mpr v.property⟩
  rw [same_leaf h x b p c d e m] at ea l
  rw [← ev] at l
  cases p
  · exact le_antisymm (ea.le.trans (neg_le_neg g)) l
  · exact le_antisymm l ((neg_le_neg g).trans ea.ge)

theorem rolled (x : State C → ℝ) (b : Position) (p : Bool) (c : C) :
    roll r (reflect u x) b p c = -roll t x b (!p) (u c) := by
  unfold roll post
  simp only [Sum.elim_inr,← neg_div]
  congr 1
  apply sum_neg
  exact fun d _ => optimal_roll h x b p c d d (fun _ => Iff.rfl)

theorem operator (x : State C → ℝ) :
    T _ (game r) (reflect u x) = reflect u (T _ (game t) x) := by
  funext s
  rcases s with ⟨b,p,c⟩
  unfold reflect
  dsimp only
  rw [formula,formula]
  change (if r.canOffer p c then
    if p then min (roll r (reflect u x) b p c)
      (max (r.pass p c) (roll r (reflect u x) b p (r.accepted p c)))
    else max (roll r (reflect u x) b p c)
      (min (r.pass p c) (roll r (reflect u x) b p (r.accepted p c)))
    else roll r (reflect u x) b p c) = _
  rw [h.allowed,h.passed,rolled h,rolled h,h.taken]
  cases p <;> simp only [Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,
    negative_max,negative_min] <;> split <;> rfl

theorem value_dual [Fintype C] : value _ (game r) = reflect u (value _ (game t)) := by
  apply (unique _ _).unique (equation _ _)
  rw [operator h,equation]

#print axioms value_dual
end DoubleSix.Exchange
