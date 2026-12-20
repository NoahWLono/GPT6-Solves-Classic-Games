import DoubleSix.HeatScale
import DoubleSix.Exact

/-! The neutral slope is rational. For a fixed rational scale the test
price is linear from its root to a nearby rational point. Two evaluations
in this interval, both rational, determine the root. -/
namespace DoubleSix.Heat
open DoubleSix.Rational DoubleSix.Full DoubleSix.Executable
open DoubleSix.Cell DoubleSix.Segment Filter Topology Set
open DoubleSix.Enumerate (Fifteen)

def award (u σ : ℚ) (p : Bool) (j : ℕ) : ℚ :=
  (if p then -(j:ℚ) else j) + u*(j^2-σ*j)

def schedule (k : ℕ) (u σ : ℚ) : Rewards (Capped k) where
  canOffer p c := eligible p c && true
  accepted := accept
  pass p c := award u σ p (Cube.stake (decode c))
  win p c l := award u σ p (Cube.stake (decode c) * Cube.factor l false (decode c))

def oracle (n : Fifteen) (k : ℕ) (u σ : ℚ) := Exact.opening (schedule k u σ) n

theorem correct (n : Fifteen) (k : ℕ) (u σ : ℚ) :
    (oracle n k u σ : ℝ) = H k (test u σ) := by
  have payeq : (fun p j => (award u σ p j : ℝ)) = test u σ := by
    funext p j
    cases p <;> simp [award,test,z]
  unfold oracle H
  rw [Exact.opening_correct,← payeq]
  rfl

variable {k : ℕ} {σ δ : ℝ}

theorem root_rat {u : ℚ} (hu : 0 < (u:ℝ)) (e : H k (test u σ) = 0) : RatValue σ := by
  have h : ∀ᶠ v in 𝓝 σ, ∀ t, 0 ≤ t → t ≤ 1 →
      H k (combine t (test u σ) (test u v)) = mix t (H k (test u σ)) (H k (test u v)) :=
    (continuous_test u).continuousAt.eventually (star k (test u σ))
  obtain ⟨a,b,⟨left,right⟩,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨c,sc,cb⟩ := exists_rat_btwn right
  obtain ⟨d,sd,dc⟩ := exists_rat_btwn sc
  let t := ((d:ℝ)-σ)/(c-σ)
  have eq : t*(c-σ) = d-σ := div_mul_cancel₀ _ (sub_pos.mpr sc).ne'
  have blend : combine t (test u σ) (test u c) = test u d := by
    funext p j
    simp only [combine,mix,test]
    rw [show (d:ℝ) = t*(c-σ)+σ by linarith only [eq]]
    ring
  have l := all (show (c:ℝ) ∈ Ioo a b from ⟨left.trans sc,cb⟩) t
    (div_nonneg (sub_nonneg.mpr sd.le) (sub_nonneg.mpr sc.le))
    ((div_le_one (sub_pos.mpr sc)).mpr (by linarith only [dc]))
  change H k (combine t (test u σ) (test u c)) =
    mix t (H k (test u σ)) (H k (test u c)) at l
  rw [blend,e,mix,mul_zero,zero_add] at l
  have lt : H k (test u c) < H k (test u d) := dec k hu dc
  let f := oracle ⟨15,rfl⟩ k u
  refine ⟨(d*f c - c*f d) / (f c - f d),?_⟩
  simp only [f,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,correct]
  apply (div_eq_iff (sub_neg.mpr lt).ne).mpr
  rw [l]
  linear_combination -H k (test u c) * eq

theorem rational (s : Stable k σ δ) : RatValue σ := by
  obtain ⟨u,hu,h⟩ := exists_rat_btwn s.1
  exact root_rat hu (s.2 _ (by rw [abs_of_pos hu]; exact h.le))

#print axioms rational
#print axioms correct
end DoubleSix.Heat
