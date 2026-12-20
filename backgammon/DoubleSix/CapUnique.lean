import DoubleSix.CapMiddle
import DoubleSix.PriceBook

/-! Convergence of just the take prices from an ordinary first offer is a
complete test for uniqueness of the normalized Bellman equations. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Personal (normalized)
open Filter Topology

variable {j : Bool} {x y : Node → ℝ}

theorem determine (hx : F j x = x) (hy : F j y = y)
    (le : ∀ s, x (afterTake s) ≤ y (afterTake s)) : x ≤ y := by
  classical
  let cut : Game (layout Rights) := fun s =>
    if y s < x s then game (Executable.terms (unitRoll j)) s else .leaf (.inl (x s))
  have bound (s : Node) (bad : y s < x s) : x s ≤ R j x s ∧ R j y s ≤ y s := by
    have a := congrFun hx s
    have b := congrFun hy s
    rw [F,PriceBook.fixed_after_take j hx] at a
    rw [F,PriceBook.fixed_after_take j hy] at b
    by_cases ok : mayOffer s
    · have h := mul_le_mul_of_nonneg_left (le s) (by norm_num : (0:ℝ) ≤ 2)
      rw [if_pos ok] at a b
      by_cases p : s.2.1 = true
      · rw [if_pos p] at a b
        have r := max_le_max (le_refl (-1:ℝ)) h
        have w := min_le_right (R j x s) (max (-1) (2*x (afterTake s)))
        rw [a] at w
        exact ⟨a.ge.trans (min_le_left _ _),(min_le_iff.mp b.le).resolve_right
          (not_le.mpr (bad.trans_le (w.trans r)))⟩
      rw [if_neg p] at a b
      have r := min_le_min (le_refl (1:ℝ)) h
      have w := le_max_right (R j y s) (min 1 (2*y (afterTake s)))
      rw [b] at w
      exact ⟨(le_max_iff.mp a.ge).resolve_right (not_le.mpr ((r.trans w).trans_lt bad)),
        (le_max_left _ _).trans b.le⟩
    rw [if_neg ok] at a b
    exact ⟨a.ge,b.le⟩
  have low : x ≤ T _ cut x := by
    intro s
    by_cases w : y s < x s
    · simpa only [T,cut,if_pos w] using
        (show x s ≤ T _ (game (Executable.terms (unitRoll j))) x s from (bound s w).1)
    simp [T,cut,w,fold,post]
  have high : T _ cut y ≤ y := by
    intro s
    by_cases w : y s < x s
    · simpa only [T,cut,if_pos w] using
        (show T _ (game (Executable.terms (unitRoll j))) y s ≤ y s from (bound s w).2)
    simpa [T,cut,w,fold,post] using (not_lt.mp w)
  exact (enclose _ cut x y low high).1.trans (enclose _ cut x y low high).2

def stableTakes (j : Bool) :=
  ∀ s, ∃ z, Tendsto (fun n => symmetric j n (afterTake s)) atTop (𝓝 z)

def unique (j : Bool) := ∃! x, F j x = x

theorem same_limits (j : Bool) (h : stableTakes j) {a b : Node → ℝ} (env : envelopes j a b) :
    a=b := by
  obtain ⟨l,u,v,r⟩ := limits j
  have al : a=l := tendsto_nhds_unique env.lower v.lower
  have bu : b=u := tendsto_nhds_unique env.upper v.upper
  apply le_antisymm env.ordered.2.1 (determine env.highEq env.lowEq ?_)
  intro s
  have k := (r s (!s.2.1)).2.2.2.2.mp (h s)
  rw [al,bu]
  exact k.ge

theorem by_takes (j : Bool) (h : stableTakes j) : unique j := by
  obtain ⟨a,b,hg,ha,hb⟩ := Personal.limits j
  have eq := same_limits j h hg
  rw [← eq] at hb
  refine ⟨a,hg.lowEq,?_⟩
  intro x fixed
  funext s
  exact tendsto_nhds_unique (tendsto_const_nhds (x:=x s) (f:=atTop (α:=ℕ)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pi_nhds.mp ha s)
      (tendsto_pi_nhds.mp hb s) (fun n => (Personal.extremal_bound j fixed n s).1)
        (fun n => (Personal.extremal_bound j fixed n s).2))

theorem converges (u : unique j) (hx : F j x = x) : Tendsto (symmetric j) atTop (𝓝 x) := by
  obtain ⟨a,b,hg,ha,hb⟩ := Personal.limits j
  rw [u.unique hg.lowEq hx] at ha
  rw [u.unique hg.highEq hx] at hb
  apply tendsto_pi_nhds.mpr
  intro s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pi_nhds.mp ha s)
    (tendsto_pi_nhds.mp hb s) (fun n => (bracket j n).1 s) (fun n => (bracket j n).2 s)

theorem test (j : Bool) : unique j ↔ stableTakes j := by
  refine ⟨fun u s => ?_,by_takes j⟩
  obtain ⟨x,hx⟩ := u.exists
  exact ⟨_,tendsto_pi_nhds.mp (converges u hx) _⟩

#print axioms test
#print axioms converges
end DoubleSix.CapParity
