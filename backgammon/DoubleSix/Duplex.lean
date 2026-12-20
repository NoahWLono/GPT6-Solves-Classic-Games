import DoubleSix.Coordinate

/-! An affine comparison in which either side may have additional cube
rights. The lower units may change on accepting a minimizing offer.
A new lower scale and the pass option can together dominate the old
units even when neither dominates them separately. -/
namespace DoubleSix.Coordinate
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Transport
open Function Filter Topology

variable {X Y : Type}

def quiet (r : Terms X) : Terms X :=
  {r with canOffer := fun p c => if p then false else r.canOffer p c}

def Duplex (r : Terms X) (t : Terms Y) (R : Units → X → Y → Prop) (v : Units) : Prop :=
  (∀ u, Compare (quiet r) (quiet t) (R u) u v) ∧
  (∀ {u c d}, R u c d → t.canOffer true d = true →
    ∃ w, R w c (t.accepted true d) ∧
      ∀ z, u.eval z ≤ max (v.eval (t.pass true d)) (w.eval z))

variable {r : Terms X} {t : Terms Y} {R : Units → X → Y → Prop} {v : Units}

section
variable (h : Duplex r t R v)
include h

theorem Duplex.step {x y} (ord : ∀ u, Ordered (R u) u v x y) :
    ∀ u, Ordered (R u) u v (T _ (game r) x) (T _ (game t) y) := by
  intro u c d cd b p
  cases p
  · exact (h.1 u).step (ord u) cd b false
  have left : u.eval (T _ (game r) x (b,true,c)) ≤ u.eval (roll r x b true c) := by
    apply u.mono
    rw [formula]
    split
    · exact min_le_left _ _
    · exact le_rfl
  have direct : u.eval (roll r x b true c) ≤ v.eval (roll t y b true d) :=
    (h.1 u).rolls (ord u) cd b true
  apply left.trans
  rw [formula]
  by_cases a : t.canOffer true d = true
  · rw [if_pos a,if_pos rfl,v.low,v.high]
    obtain ⟨w,rel,win⟩ := h.2 cd a
    have second : w.eval (roll r x b true c) ≤
        v.eval (roll t y b true (t.accepted true d)) :=
      (h.1 w).rolls (ord w) rel b true
    exact le_min direct ((win _).trans (max_le_max le_rfl second))
  rw [if_neg a]
  exact direct

theorem Duplex.values [Fintype X] [Fintype Y] {i j : ℝ}
    (origin : ∀ {u c d}, R u c d → u.eval i ≤ v.eval j) :
    ∀ u, Ordered (R u) u v (value _ (game r)) (value _ (game t)) := by
  have steps (n : ℕ) : ∀ u, Ordered (R u) u v
      ((T _ (game r))^[n] (fun _ => i)) ((T _ (game t))^[n] (fun _ => j)) := by
    induction n with
    | zero =>
      intro u c d rel _ _
      exact origin rel
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact h.step ih
  intro u c d cd b p
  have x := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game r)) (fun _ => i)) (b,p,c)
  have y := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game t)) (fun _ => j)) (b,p,d)
  apply le_of_tendsto_of_tendsto ((x.const_mul u.a).add_const u.b) ((y.const_mul v.a).add_const v.b)
  apply Eventually.of_forall
  intro n
  simpa only [iterate_mul,Units.eval] using steps (1260*n) u cd b p

end

variable {k m : ℕ} {r : Terms (Capped k)} {t : Terms (Capped m)}
    {R : Units → Capped k → Capped m → Prop}

theorem Duplex.opening (g : Duplex r t R v) {u : Units} {i j : ℝ}
    (origin : ∀ {w c d}, R w c d → w.eval i ≤ v.eval j) (start : R u none none) :
    u.eval (openingValue r) ≤ v.eval (openingValue t) := by
  have a := u.average (first r) Cube.opening Cube.opening_mass.2.1 (by decide)
  have b := v.average (first t) Cube.opening Cube.opening_mass.2.1 (by decide)
  norm_num at a b
  rw [openingValue,openingValue,a,b]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Bear.sum_mono
  intro z _
  exact (g.1 u).choices (g.values origin u) start initial (decide (z.1 < z.2)) z

#print axioms Duplex.opening
end DoubleSix.Coordinate
