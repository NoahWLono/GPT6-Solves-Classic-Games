import DoubleSix.MatchRate
import DoubleSix.ExpRay

/-! Exact zero set and shape of the proposed rate, including on the
coordinate axes. No strict convexity or uniqueness of a tangent is
required. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

variable {x y z w q t : ℝ}

theorem ray_between (py : 0 ≤ y) (lt : Tilt.critical*y < x) :
    ∃ u v : ℕ, 0 < v ∧ Tilt.critical < u/(v:ℝ) ∧ (u:ℝ)*y < v*x := by
  rcases py.eq_or_lt with e|p
  · subst y
    refine ⟨2,1,by decide,?_,?_⟩
    · norm_num
      linarith only [Tilt.quadratic.1]
    simpa using lt
  obtain ⟨u,v,vp,hi,lo⟩ := Tilt.between (zero_le_one.trans Tilt.start)
    ((lt_div_iff₀ p).mpr lt)
  refine ⟨u,v,vp,hi,?_⟩
  rw [mul_comm (v:ℝ)]
  exact (div_lt_div_iff₀ (Nat.cast_pos.mpr vp) p).mp lo

theorem positive_iff (px : 0 ≤ x) (py : 0 ≤ y) :
    0 < rate x y ↔ Tilt.critical * y < x := by
  refine ⟨fun h => lt_of_not_ge (fun le => not_lt_of_ge (zero px py le).le h),?_⟩
  intro high
  obtain ⟨u,v,vp,hi,lo⟩ := ray_between py high
  obtain ⟨base,one,test⟩ := Exponential.ray vp hi
  have p := zero_lt_one.trans one
  have ok : family.accepts (v * log base) (u * log base) := by
    refine Or.inr ?_
    rw [exp_neg,exp_nat_mul,exp_nat_mul,exp_log p,← one_div]
    exact test
  refine lt_of_lt_of_le ?_ ((face ok).price _ _ px py)
  unfold line
  linarith only [mul_lt_mul_of_pos_left lo (log_pos one)]

theorem flat_iff (px : 0 ≤ x) (py : 0 ≤ y) :
    rate x y = 0 ↔ x ≤ Tilt.critical*y := by
  exact ⟨fun e => le_of_not_gt (fun lt => not_lt_of_ge e.le ((positive_iff px py).mpr lt)),
    zero px py⟩

theorem scale (px : 0 ≤ x) (py : 0 ≤ y) (pq : 0 ≤ q) :
    rate (x*q) (y*q) = rate x y * q :=
  homogeneous family px py pq

theorem convex (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) (pw : 0 ≤ w)
    (pq : 0 ≤ q) (q1 : q ≤ 1) :
    rate (x*q+z*(1-q)) (y*q+w*(1-q)) ≤ rate x y*q + rate z w*(1-q) := by
  have h := sub_nonneg.mpr q1
  rw [← scale px py pq,← scale pz pw h]
  exact subadditive family (mul_nonneg px pq) (mul_nonneg py pq)
    (mul_nonneg pz h) (mul_nonneg pw h)

theorem slope (rt : Root H t) (px : 0 ≤ x) (py : 0 ≤ y) (le : x ≤ z) :
    rate z y ≤ rate x y + log t * (z-x) := by
  apply maximal
  intro a b ok
  have paid : line a b x y ≤ rate x y := (face ok).price x y px py
  have c : a ≤ log t := by
    rcases ok with ⟨rfl,_⟩|test
    · exact log_nonneg rt.1
    exact (le_log_iff_exp_le (zero_lt_one.trans_le rt.1)).mpr (test.below rt).le
  unfold line at *
  linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr le),paid]

theorem axis (rt : Root H t) (px : 0 ≤ x) : rate x 0 = log t * x := by
  have z : rate 0 0 = 0 := zero le_rfl le_rfl (by simp)
  refine le_antisymm (by simpa [z] using slope rt le_rfl le_rfl px) ?_
  by_cases xp : x = 0
  · simp [xp,z]
  have xp' := lt_of_le_of_ne px (Ne.symm xp)
  by_contra! short
  have low := (div_lt_iff₀ xp').mpr short
  let err := (log t-rate x 0/x)/2
  obtain ⟨a,b,ok,close⟩ := nearEdge rt (show 0 < err by unfold err; linarith only [low])
  have lower : a ≤ rate x 0/x := by
    rw [le_div_iff₀ xp']
    simpa [line,rate] using (face ok).price _ _ px (le_refl (0:ℝ))
  unfold err at close
  linarith only [low,lower,close]

#print axioms positive_iff
#print axioms convex
#print axioms axis
end
end DoubleSix.MatchRate
