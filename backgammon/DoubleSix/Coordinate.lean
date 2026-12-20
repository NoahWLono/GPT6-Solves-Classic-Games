import DoubleSix.Scores
import Mathlib.Tactic.FieldSimp

/-! Comparing two versions of the same full-board race or contact game.
The payoff units can be changed on either side. A redundant offer on
the left can be bounded by the option to roll on the right. -/
namespace DoubleSix.Coordinate
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Transport
open DoubleSix.Bear (rolls)
open Function Filter Topology

structure Units where
  a : ℝ
  b : ℝ
  pos : 0 ≤ a

noncomputable def Units.eval (u : Units) (x : ℝ) := u.a*x+u.b

variable {X Y : Type} {u v : Units}

theorem Units.mono (U : Units) {x y : ℝ} (h : x ≤ y) : U.eval x ≤ U.eval y :=
  add_le_add_right (mul_le_mul_of_nonneg_left h U.pos) _

theorem Units.high (U : Units) (x y : ℝ) :
    U.eval (max x y) = max (U.eval x) (U.eval y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (U.mono h)]
  · rw [max_eq_left h,max_eq_left (U.mono h)]

theorem Units.low (U : Units) (x y : ℝ) :
    U.eval (min x y) = min (U.eval x) (U.eval y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (U.mono h)]
  · rw [min_eq_right h,min_eq_right (U.mono h)]

theorem Units.average (U : Units) (f : Roll → ℝ) (l : List Roll) {n : ℕ}
    (len : l.length = n) (pos : 0 < n) :
    U.eval ((l.map f).sum / (n:ℝ)) = (l.map fun r => U.eval (f r)).sum / (n:ℝ) := by
  have sum (k : List Roll) :
      (k.map fun r => U.eval (f r)).sum = U.a * (k.map f).sum + k.length * U.b := by
    induction k with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.length_cons]
      unfold Units.eval
      push_cast
      ring
  rw [sum,len,Units.eval]
  have nz : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Only the trailer (player zero) may have a live offer. This includes
the special case of a completely disabled cube. -/
structure Compare (r : Terms X) (t : Terms Y) (R : X → Y → Prop) (u v : Units) : Prop where
  closed : ∀ {c d}, R c d → r.canOffer true c = false ∧ t.canOffer true d = false
  win : ∀ {c d}, R c d → ∀ p l, u.eval (r.win p c l) ≤ v.eval (t.win p d l)
  offer : ∀ {c d}, R c d → r.canOffer false c = true →
    R (r.accepted false c) d ∨
    (t.canOffer false d = true ∧ u.eval (r.pass false c) ≤ v.eval (t.pass false d) ∧
      R (r.accepted false c) (t.accepted false d))

variable {r : Terms X} {t : Terms Y} {R : X → Y → Prop}

def Ordered (R : X → Y → Prop) (u v : Units) (x : State X → ℝ) (y : State Y → ℝ) : Prop :=
  ∀ {c d}, R c d → ∀ b p, u.eval (x (b,p,c)) ≤ v.eval (y (b,p,d))

section
variable (h : Compare r t R u v)
include h

theorem Compare.choices {x y} (ord : Ordered R u v x y) {c d} (cd : R c d)
    (b : Position) (p : Bool) (z : Roll) :
    u.eval (fold (pay _ x) (Full.choices r (b,p,c) c z)) ≤
      v.eval (fold (pay _ y) (Full.choices t (b,p,d) d z)) := by
  let s : State X := (b,p,c)
  let w : State Y := (b,p,d)
  have each (m : Plays s z) :
      u.eval (pay _ x (next r s c z m)) ≤ v.eval (pay _ y (next t w d z m)) := by
    by_cases done : finished m.val.2.swap
    · simp only [next,dif_pos done,pay,Sum.elim_inl,id]
      exact h.win cd p _
    · simp only [next,dif_neg done,pay,Sum.elim_inr]
      exact ord cd _ _
  obtain ⟨⟨m,em⟩,mx⟩ := all_actions r s c z (pay _ x)
  obtain ⟨⟨n,en⟩,ny⟩ := all_actions t w d z (pay _ y)
  have l := mx n
  have j := ny m
  by_cases hp : p = true
  · change (if p then _ else _) at l
    rw [if_pos hp] at l
    apply (u.mono l).trans
    exact (each n).trans (congrArg v.eval en.symm).le
  · change (if p then _ else _) at j
    rw [if_neg hp] at j
    exact (congrArg u.eval em).le.trans ((each m).trans (v.mono j))

theorem Compare.rolls {x y} (ord : Ordered R u v x y) {c d} (cd : R c d)
    (b : Position) (p : Bool) :
    u.eval (roll r x b p c) ≤ v.eval (roll t y b p d) := by
  let F (z : Roll) := fold (pay _ x) (Full.choices r (b,p,c) c z)
  let G (z : Roll) := fold (pay _ y) (Full.choices t (b,p,d) d z)
  have e := u.average F Bear.rolls Bear.mass.1 (by decide)
  have f := v.average G Bear.rolls Bear.mass.1 (by decide)
  norm_num at e f
  change u.eval ((Bear.rolls.map F).sum / 36) ≤ v.eval ((Bear.rolls.map G).sum / 36)
  rw [e,f]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Bear.sum_mono _ _ _ fun z _ => h.choices ord cd b p z

theorem Compare.step {x y} (ord : Ordered R u v x y) :
    Ordered R u v (T _ (game r) x) (T _ (game t) y) := by
  intro c d cd b p
  have direct := h.rolls ord cd b p
  rw [formula,formula]
  cases p
  · simp only [Bool.false_eq_true,if_false]
    have right : v.eval (roll t y b false d) ≤
        v.eval (if t.canOffer false d then max (roll t y b false d)
          (min (t.pass false d) (roll t y b false (t.accepted false d)))
          else roll t y b false d) := by
      apply v.mono
      split
      · exact le_max_left _ _
      · exact le_rfl
    by_cases can : r.canOffer false c = true
    · rw [if_pos can,u.high,u.low]
      refine max_le (direct.trans right) ?_
      rcases h.offer cd can with alt | ⟨yes,win,rel⟩
      · exact (min_le_right _ _).trans ((h.rolls ord alt b false).trans right)
      rw [if_pos yes,v.high,v.low]
      exact (min_le_min win (h.rolls ord rel b false)).trans (le_max_right _ _)
    rw [if_neg can]
    exact direct.trans right
  · rw [(h.closed cd).1,(h.closed cd).2,if_neg (by decide),if_neg (by decide)]
    exact direct

theorem Compare.values [Fintype X] [Fintype Y] {i j : ℝ} (origin : u.eval i = v.eval j) :
    Ordered R u v (value _ (game r)) (value _ (game t)) := by
  have steps (n : ℕ) : Ordered R u v ((T _ (game r))^[n] (fun _ => i)) ((T _ (game t))^[n] (fun _ => j)) := by
    induction n with
    | zero => exact fun _ _ _ => origin.le
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact h.step ih
  intro c d cd b p
  have x := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game r)) (fun _ => i)) (b,p,c)
  have y := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game t)) (fun _ => j)) (b,p,d)
  apply le_of_tendsto_of_tendsto ((x.const_mul u.a).add_const u.b) ((y.const_mul v.a).add_const v.b)
  apply Eventually.of_forall
  intro n
  simpa only [iterate_mul,Units.eval] using steps (1260*n) cd b p

end
variable {k m : ℕ} {r : Terms (Capped k)} {t : Terms (Capped m)}
  {R : Capped k → Capped m → Prop}

theorem Compare.opening (g : Compare r t R u v)
    {i j : ℝ} (origin : u.eval i = v.eval j) (start : R none none) :
    u.eval (openingValue r) ≤ v.eval (openingValue t) := by
  have a := u.average (first r) Cube.opening Cube.opening_mass.2.1 (by decide)
  have b := v.average (first t) Cube.opening Cube.opening_mass.2.1 (by decide)
  norm_num at a b
  rw [openingValue,openingValue,a,b]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Bear.sum_mono
  intro z _
  exact g.choices (g.values origin) start initial (decide (z.1 < z.2)) z

#print axioms Compare.opening
end DoubleSix.Coordinate
