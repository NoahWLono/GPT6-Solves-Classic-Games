import DoubleSix.WarpStep

/-! Pointwise comparison to a rescaled exactly neutral prize. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Cell Real
noncomputable section
variable {k : ℕ} {C e s u q y σ δ x t N : ℝ} {h : 1 ≤ σ}

def target (k : ℕ) (h : 1 ≤ σ) (C x t : ℝ) := U h (x+fee k C x t) t
def next (k : ℕ) (h : 1 ≤ σ) (C x t : ℝ) : Prize :=
  fun p j => target k h C (x-z p j) (t-j)

theorem budget (h : 1 ≤ σ) (w : Zone k C e s u q) (eq : s*y = u+q)
    (pn : 0 ≤ N) (big : 32*N ≤ C) :
    density h y * N * (1+|y|)^2 * s^3 ≤ s*density h y*(C/4*(s^2+u^2)) := by
  have p := w.positive.le
  have a := pow_le_pow_left₀ (mul_nonneg p (by positivity)) (w.size_y eq) 2
  have b : s^2*(1+|y|)^2 ≤ 8*(s^2+u^2) := by
    nlinarith only [a,sq_abs u,sq_nonneg (s-|u|)]
  have q := (density_pos h y).le
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg p q) pn),
    mul_le_mul_of_nonneg_left big (mul_nonneg (mul_nonneg p q)
      (add_nonneg (sq_nonneg s) (sq_nonneg u)))]

def Window (k : ℕ) (h : 1 ≤ σ) (δ N : ℝ) :=
  ∀ C e x t : ℝ, 32*N ≤ C → 2*e ≤ δ →
    2*(D k:ℝ) ≤ t → Zone k C e (1/√t) (x/t) (fee k C x t/t) →
    target k h C x t ≤ H k (next k h C x t)

theorem compare (h : 1 ≤ σ) (stable : Stable k σ δ) :
    ∃ N : ℝ, 0 ≤ N ∧ Window k h δ N := by
  have dk : 1 < (D k:ℝ) := by exact_mod_cast size k
  obtain ⟨N,pn,expand⟩ := relative h (D:=2*(D k:ℝ)+1) (by linarith)
  refine ⟨N,pn,?_⟩
  intro C e x t big small dt w
  let s := 1/√t
  let u := x/t
  let q := fee k C x t/t
  let X := x+fee k C x t
  let y := X/√t
  let r := factor C u
  let b := 1+|y|
  have pt : 0 < t := by linarith
  have p := w.positive
  have eq : s*y = u+q := by
    unfold s y X u q
    rw [div_mul_div_comm,one_mul,← sq,sq_sqrt pt.le,add_div]
  have radial : |r * radiusTerm σ y s| ≤ δ := by
    rw [abs_mul,abs_of_nonneg w.scale.1]
    exact (mul_le_mul w.scale.2 (w.radial h eq) (abs_nonneg _) (by norm_num)).trans small
  have sb : s*b ≤ 1 := by unfold b; linarith only [w.size_y eq,w.first,w.small]
  have xu : |x/t| ≤ 1 := by linarith only [w.first,w.small,p]
  change tail h y ≤ _
  rw [← neutral_prize stable (mul_nonneg w.positive.le w.scale.1) y (r*radiusTerm σ y s),
    cut,if_pos radial]
  apply mono
  intro p j pj dj
  let z' := r*z p j+gain C s u j
  obtain ⟨_,jt,_,st⟩ := scale_ok (k:=k) (t:=t) (by push_cast; exact dt) dj
  have jd : (j:ℝ) ≤ D k := by exact_mod_cast dj
  have e0 := expand j z' y s b (Nat.cast_nonneg _) (by linarith) (w.bounded p dj)
    w.positive.le st (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one) sb
  have f : localPrize h (s*r) y (r*radiusTerm σ y s) p j ≤ along h j z' y s := by
    have a := w.improves h eq p pj dj
    dsimp only at a
    have law := budget h w eq pn big
    unfold b at e0
    unfold z' r
    linarith only [a,law,(abs_le.mp e0).1]
  apply f.trans
  unfold along y s next target U
  rw [at_score pt jt]
  apply down
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have zd : |z p j| ≤ (D k:ℝ) := by cases p <;> simpa [z] using dj
  exact child (zero_le_one.trans w.cost) pt (by linarith : 2*(j:ℝ) ≤ t)
    (by exact_mod_cast pj) jd zd xu

#print axioms compare
end
end DoubleSix.Heat.Warp
