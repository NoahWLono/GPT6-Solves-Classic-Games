import DoubleSix.HeatLocal
import DoubleSix.GaussRelative

/-! At |y| ≤ b a left shift of L/t in each child's score difference,
L of order b², absorbs the Taylor deficit point by point. -/
namespace DoubleSix.Heat
open DoubleSix.Bell DoubleSix.Cell Real
noncomputable section

variable {σ a s t y C b δ M A : ℝ} {h : 1 ≤ σ} {k j : ℕ}

theorem gain (h : 1 ≤ σ) (p : Bool) (j : ℕ) (s y a : ℝ) :
    approximation h j (z p j + a) y s =
    localPrize h s y (radiusTerm σ y s) p j +
      (s*density h y * a) * (1+radiusTerm σ y s * (2*z p j+a)) := by
  rw [← identify]
  unfold approximation radiusTerm
  ring

theorem improve (h : 1 ≤ σ) (ps : 0 ≤ s) (pa : 0 ≤ a) (sa : a ≤ 1)
    (small : |radiusTerm σ y s| * (2*D k+1) ≤ 1/2) (p : Bool) (dj : j ≤ D k) :
    localPrize h s y (radiusTerm σ y s) p j + s*density h y*a/2 ≤
      approximation h j (z p j + a) y s := by
  have zd : |z p j| ≤ (D k:ℝ) := by cases p <;> simpa [z] using dj
  have e : |2*z p j+a| ≤ 2*(D k:ℝ)+1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg pa,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have u : |radiusTerm σ y s * (2*z p j+a)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans small
  rw [gain,div_eq_mul_one_div]
  have v : 1/2 ≤ 1 + radiusTerm σ y s * (2*z p j+a) := by linarith only [(abs_le.mp u).1]
  exact add_le_add_left (mul_le_mul_of_nonneg_left v
    (mul_nonneg (mul_nonneg ps (density_pos h y).le) pa)) _

theorem parameters (k : ℕ) (pc : 0 ≤ C) (pd : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b M s y : ℝ, 1 ≤ b → A*b^2 ≤ M → 0 ≤ s →
      M*s^2 ≤ 1 → |y| ≤ b →
      2*C*b^2 ≤ M ∧ s*b ≤ 1 ∧ |s*y| ≤ δ ∧ |s*y| *(2*D k+1) ≤ 1/2 := by
  let w := min 1 (min δ (1/(2*(2*D k+1:ℝ))))
  have pw : 0 < w := by unfold w; positivity
  let A := 1+2*C+(1/w)^2
  have g : 1 ≤ A := by unfold A; linarith only [pc,sq_nonneg (1/w)]
  refine ⟨A,g,?_⟩
  intro b M s y hb m ps ms yb
  have l : (1/w)^2*b^2 ≤ M :=
    (mul_le_mul_of_nonneg_right (show (1/w)^2 ≤ A by unfold A; linarith) (sq_nonneg _)).trans m
  have q : s*b ≤ w := by
    have e : (s*b/w)^2 ≤ 1 := by
      rw [show (s*b/w)^2 = (1/w)^2*b^2*s^2 by ring]
      exact (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ms
    have a : s*b/w ≤ 1 := by nlinarith [sq_nonneg (s*b/w-1)]
    exact (div_le_one pw).mp a
  have r : |s*y| ≤ w := by
    rw [abs_mul,abs_of_nonneg ps]
    exact (mul_le_mul_of_nonneg_left yb ps).trans q
  refine ⟨(mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans m,q.trans (min_le_left _ _),
    r.trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  · unfold A
    linarith only [sq_nonneg (1/w)]
  have d : |s*y| ≤ 1/(2*(2*D k+1)) := r.trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 2*(2*D k+1))).mp d]

def Offset (k : ℕ) (h : 1 ≤ σ) (A : ℝ) :=
  ∀ b M t x : ℝ, 1 ≤ b → A*b^2 ≤ M → 2*(D k:ℝ) ≤ t → M ≤ t →
    |x/√t| ≤ b → U h x t ≤ H k (bundle h (x-M/t) t)

theorem offset (h : 1 ≤ σ) (stable : Stable k σ δ) :
    ∃ A : ℝ, 1 ≤ A ∧ Offset k h A := by
  have l : 1 < (D k:ℝ) := by exact_mod_cast size k
  obtain ⟨C,pc,expand⟩ := relative h (D:=(D k:ℝ)+1) (by linarith)
  obtain ⟨A,ha,r⟩ := parameters k pc stable.1
  refine ⟨A,ha,?_⟩
  intro b M t x hb m dt mt yb
  have pt : 0 < t := by linarith
  have pm : 0 ≤ M := (mul_nonneg (zero_le_one.trans ha) (sq_nonneg _)).trans m
  let s := 1/√t
  let y := x/√t
  let a := M/t
  have ps : 0 ≤ s := by unfold s; positivity
  have sa : a ≤ 1 := (div_le_one pt).mpr mt
  have pa : 0 ≤ a := div_nonneg pm pt.le
  have eq : M*s^2 = a := by unfold a s; rw [div_pow,one_pow,sq_sqrt pt.le]; ring
  obtain ⟨big,sb,tiny,small⟩ := r b M s y hb m ps (eq.le.trans sa) yb
  have hw : |radiusTerm σ y s| ≤ |s*y| := by
    rw [radiusTerm,abs_div,abs_of_pos (by linarith : 0 < 2*σ)]
    exact div_le_self (abs_nonneg _) (by linarith)
  change tail h y ≤ _
  rw [← neutral_prize stable ps y (radiusTerm σ y s),cut,if_pos (hw.trans tiny)]
  apply mono
  intro p j _ dj
  have q := improve h ps pa sa ((mul_le_mul_of_nonneg_right hw
    (by positivity : (0:ℝ) ≤ 2*D k+1)).trans small) p dj
  have zd : |z p j| ≤ (D k:ℝ) := by cases p <;> simpa [z] using dj
  have bd : |z p j+a| ≤ (D k:ℝ)+1 := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg pa]
    exact add_le_add zd sa
  obtain ⟨_,jt,_,st⟩ := scale_ok (k:=k) (t:=t) (by push_cast; exact dt) dj
  have e := expand j (z p j+a) y s b (Nat.cast_nonneg _)
    (by have d : (j:ℝ) ≤ D k := by exact_mod_cast dj
        linarith) bd ps st hb yb sb
  have price : along h j (z p j+a) y s = bundle h (x-M/t) t p j := by
    unfold along y s
    rw [at_score pt jt,show x-(z p j+a) = x-M/t-z p j by unfold a; ring]
    rfl
  rw [price] at e
  have budget : density h y*C*b^2*s^3 ≤ s*density h y*a/2 := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_right big (mul_nonneg (density_pos h y).le (pow_nonneg ps 3))]
  linarith only [q,budget,(abs_le.mp e).1]

#print axioms offset
end
end DoubleSix.Heat
