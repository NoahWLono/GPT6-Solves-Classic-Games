import DoubleSix.WarpGlobal

/-! Logarithmic displacement implies a sharper absolute approximation
uniformly over the entire score quadrant. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest Real
noncomputable section
variable {k n m : ℕ} {C x t σ b : ℝ} {h : 1 ≤ σ}

theorem bounded (law : Law k h C) (hn : 0 < n) (hm : 0 < m) :
    let x := (n:ℝ)-m
    let t := time n m
    let y := x/√t
    let d := fee k C x t/√t
    tail h (y+d) ≤ F k n m ∧ F k n m ≤ tail h (y-d) := by
  intro x t y d
  have v := law n m hn hm
  dsimp only [U] at v
  rw [add_div,sub_div ((n:ℝ)-m)] at v
  exact v

theorem finite_error (law : Law k h C) (pc : 1 ≤ C) (hn : 0 < n) (hm : 0 < m) :
    let x := (n:ℝ)-m
    let t := time n m
    |F k n m-tail h (x/√t)| ≤ coef h * fee k C x t/√t := by
  intro x t
  have pt : 1 ≤ t := by unfold t time; exact_mod_cast (show 1 ≤ n+m by omega)
  let y := x/√t
  let d := fee k C x t/√t
  have p : 0 ≤ d := div_nonneg (fee_nonneg k (zero_le_one.trans pc) x pt) (sqrt_nonneg _)
  obtain ⟨l,r⟩ := bounded law hn hm
  change tail h (y+d) ≤ _ at l
  change _ ≤ tail h (y-d) at r
  rw [abs_le,mul_div_assoc]
  change _ ≤ _ - tail h y ∧ _ - tail h y ≤ _
  constructor
  · linarith only [l,lip h (show y ≤ y+d by linarith)]
  linarith only [r,lip h (show y-d ≤ y by linarith)]

theorem far_error (hn : 0 < n) (hm : 0 < m) (hi : σ ≤ D k)
    (pb : 1 ≤ b) (remote : b*√(time n m)+buffer k ≤ (n:ℝ)-m) :
    |F k n m-tail h (deficit n m)| ≤ tolerance k b := by
  have pt : 0 < time n m := by unfold time; positivity
  have p := zero_le_one.trans pb
  have bp := Nat.cast_nonneg (α:=ℝ) (buffer k)
  have g : b*√(time n m) ≤ (n:ℝ)-m := by linarith
  have a : tail h (deficit n m) ≤ tolerance k b :=
    (down h ((le_div_iff₀ (sqrt_pos.mpr pt)).mpr g)).trans (exterior h hi p)
  have d : b*√(time n m) ≤ time n m := g.trans
    (by unfold time; linarith only [Nat.cast_nonneg (α:=ℝ) m])
  have v : volume k n m ≤ time n m := sub_le_self _ bp
  have c := far p pt d (show b*√(time n m) ≤ gap k n m by unfold gap; linarith) v hn hm
  rw [abs_le]
  constructor <;> linarith only [a,c,(interval k hn hm).1,Bell.nonneg h (deficit n m)]

def radius (k : ℕ) : ℝ := K k + 4*scale k + 2*(buffer k:ℝ)^2

theorem near_fee (pc : 0 ≤ C) (pt : 1 ≤ t)
    (eq : b^2 = 2*scale k*(1+log t)) (v : |x| ≤ b*√t+buffer k) :
    fee k C x t ≤ C*radius k*(1+log t) := by
  have p := log_nonneg pt
  have s := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at s
  have r : x^2 ≤ 2*b^2*t+2*(buffer k:ℝ)^2 := by
    have g : (b*√t)^2 = b^2*t := by rw [mul_pow,sq_sqrt (zero_le_one.trans pt)]
    nlinarith only [g,s,sq_nonneg (b*√t-buffer k)]
  have m : x^2/t ≤ 2*b^2+2*(buffer k:ℝ)^2 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le pt)]
    linarith only [r,mul_le_mul_of_nonneg_left pt (sq_nonneg (buffer k:ℝ))]
  rw [eq] at m
  rw [fee,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pc
  unfold radius
  linarith only [m,mul_nonneg p (sq_nonneg (buffer k:ℝ))]

def Uniform (k : ℕ) (h : 1 ≤ σ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ n m : ℕ, 0 < n → 0 < m →
    |F k n m-tail h (deficit n m)| ≤ B*(1+log (time n m))/√(time n m)

theorem uniform (law : Law k h C) (pc : 1 ≤ C) (hi : σ ≤ D k) : Uniform k h := by
  let B := max 1 (coef h*C*radius k)
  have pb : 1 ≤ B := le_max_left _ _
  refine ⟨B,zero_lt_one.trans_le pb,?_⟩
  intro n m hn hm
  let t := time n m
  let x := (n:ℝ)-m
  have pt : 1 ≤ t := by unfold t time; exact_mod_cast (show 1 ≤ n+m by omega)
  have pl := log_nonneg pt
  obtain ⟨b,p,eq,r⟩ := band_parameter k pt
  have z : tolerance k b ≤ B*(1+log t)/√t :=
    r.trans (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le pb
      (le_add_of_nonneg_right pl)) (sqrt_nonneg _))
  by_cases l : b*√t+buffer k ≤ x
  · exact (far_error hn hm hi p l).trans z
  by_cases g : b*√t+buffer k ≤ -x
  · have e : time m n = t := by unfold t time; ring
    have f := far_error (h:=h) hm hn hi p (by rw [e,show (m:ℝ)-n = -x by unfold x; ring]; exact g)
    rw [deficit,e,show (m:ℝ)-n = -x by unfold x; ring,neg_div] at f
    rw [show F k m n-tail h (-(x/√t)) = tail h (deficit n m)-F k n m by
      change _ = tail h (x/√t)-_
      linarith only [Bell.flip h (x/√t),Contest.flip k hn hm],abs_sub_comm] at f
    exact f.trans z
  have u : |x| ≤ b*√t+buffer k := abs_le.mpr ⟨by linarith,by linarith⟩
  refine (finite_error law pc hn hm).trans (div_le_div_of_nonneg_right ?_ (sqrt_nonneg t))
  have m := mul_le_mul_of_nonneg_left (near_fee (zero_le_one.trans pc) pt eq u) (coef_pos h).le
  have q : coef h*C*radius k ≤ B := le_max_right _ _
  change coef h*fee k C x t ≤ B*(1+log t)
  linarith only [m,mul_le_mul_of_nonneg_right q (by linarith : 0 ≤ 1+log t)]

#print axioms uniform
end
end DoubleSix.Heat.Warp
