import DoubleSix.GaussDecay

/-! Polynomial growth in the normalized position. All other
arguments range over bounded intervals. Separate these estimates
from the differentiation proof. -/
namespace DoubleSix.Bell
noncomputable section

def v₁ (j z r s x : ℝ) := -z*r + (j*s*r^2)*x
def v₂ (j z r s x : ℝ) := -2*z*j*s*r^3 + (j*r^2+3*j^2*s^2*r^4)*x
def v₃ (j z r s x : ℝ) :=
  -3*z*j*r^3 - 9*z*j^2*s^2*r^5 + (9*j^2*s*r^4 + 15*j^3*s^3*r^6)*x

def polynomial (b x a m n : ℝ) := (b-b^2*x^2)*a^3 + 3*b*x*a*m - n

structure Input where
  j : ℝ
  z : ℝ
  r : ℝ
  s : ℝ
  x : ℝ

def Fit (D : ℝ) (i : Input) := |i.j| ≤ D ∧ |i.z| ≤ D ∧ |i.r| ≤ 2 ∧ |i.s| ≤ 1
def Growth (D : ℝ) (n : ℕ) (f : Input → ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ i, Fit D i → |f i| ≤ C * (1+|i.x|)^n

variable {D : ℝ} {n m : ℕ} {f g : Input → ℝ}

theorem Growth.initial {c : ℝ} (p : 0 ≤ c) (b : ∀ i, Fit D i → |f i| ≤ c) :
    Growth D 0 f := ⟨c,p,by simpa only [pow_zero,mul_one] using b⟩

theorem number (D c : ℝ) : Growth D 0 (fun _ => c) :=
  Growth.initial (abs_nonneg c) (fun _ _ => le_rfl)

theorem Growth.up (a : Growth D n f) (h : n ≤ m) : Growth D m f := by
  obtain ⟨C,p,u⟩ := a
  exact ⟨C,p,fun i ok => (u i ok).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) h) p)⟩

theorem Growth.mul (a : Growth D n f) (b : Growth D m g) :
    Growth D (n+m) (fun i => f i*g i) := by
  obtain ⟨C,p,u⟩ := a
  obtain ⟨W,q,v⟩ := b
  refine ⟨C*W,mul_nonneg p q,?_⟩
  intro i ok
  rw [abs_mul,pow_add,mul_mul_mul_comm C]
  exact mul_le_mul (u i ok) (v i ok) (abs_nonneg _) (by positivity)

theorem Growth.pow (a : Growth D n f) (d : ℕ) :
    Growth D (n*d) (fun i => f i ^ d) := by
  obtain ⟨C,p,u⟩ := a
  refine ⟨C^d,pow_nonneg p _,?_⟩
  intro i ok
  rw [abs_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (u i ok) _

theorem Growth.neg (a : Growth D n f) : Growth D n (fun i => -f i) := by
  simpa only [Growth,abs_neg] using a

theorem Growth.add (a : Growth D n f) (b : Growth D n g) :
    Growth D n (fun i => f i+g i) := by
  obtain ⟨C,p,u⟩ := a
  obtain ⟨W,q,v⟩ := b
  refine ⟨C+W,add_nonneg p q,?_⟩
  intro i ok
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u i ok) (v i ok))

theorem Growth.sub (a : Growth D n f) (b : Growth D n g) :
    Growth D n (fun i => f i-g i) := by simpa only [sub_eq_add_neg] using a.add b.neg

def shape (b : ℝ) (i : Input) := polynomial b i.x
  (v₁ i.j i.z i.r i.s i.x) (v₂ i.j i.z i.r i.s i.x) (v₃ i.j i.z i.r i.s i.x)

theorem fifth (p : 0 ≤ D) (b : ℝ) : Growth D 5 (shape b) := by
  have j : Growth D 0 Input.j := Growth.initial p (fun _ h => h.1)
  have z : Growth D 0 Input.z := Growth.initial p (fun _ h => h.2.1)
  have r : Growth D 0 Input.r := Growth.initial (by norm_num : (0:ℝ) ≤ 2) (fun _ h => h.2.2.1)
  have s : Growth D 0 Input.s := Growth.initial zero_le_one (fun _ h => h.2.2.2)
  have x : Growth D 1 Input.x :=
    ⟨1,zero_le_one,fun i _ => by simp only [pow_one,one_mul]; linarith⟩
  have a : Growth D 1 (fun i => v₁ i.j i.z i.r i.s i.x) :=
    ((z.neg.mul r).up (Nat.zero_le 1)).add (((j.mul s).mul (r.pow 2)).mul x)
  have m : Growth D 1 (fun i => v₂ i.j i.z i.r i.s i.x) :=
    ((((((number D (-2)).mul z).mul j).mul s).mul (r.pow 3)).up (Nat.zero_le 1)).add
      (((j.mul (r.pow 2)).add
        ((((number D 3).mul (j.pow 2)).mul (s.pow 2)).mul (r.pow 4))).mul x)
  have t : Growth D 0 (fun i => -3*i.z*i.j*i.r^3 - 9*i.z*i.j^2*i.s^2*i.r^5) :=
    ((((number D (-3)).mul z).mul j).mul (r.pow 3)).sub
      (((((number D 9).mul z).mul (j.pow 2)).mul (s.pow 2)).mul (r.pow 5))
  have n : Growth D 1 (fun i => v₃ i.j i.z i.r i.s i.x) :=
    (t.up (Nat.zero_le 1)).add
      ((((((number D 9).mul (j.pow 2)).mul s).mul (r.pow 4)).add
        ((((number D 15).mul (j.pow 3)).mul (s.pow 3)).mul (r.pow 6))).mul x)
  have l : Growth D 2 (fun i => b-b^2*i.x^2) :=
    ((number D b).up (Nat.zero_le 2)).sub ((number D (b^2)).mul (x.pow 2))
  have u : Growth D 3 (fun i => 3*b*i.x*v₁ i.j i.z i.r i.s i.x*v₂ i.j i.z i.r i.s i.x) :=
    (((number D (3*b)).mul x).mul a).mul m
  exact ((l.mul (a.pow 3)).add (u.up (by decide : 3 ≤ 5))).sub (n.up (by decide : 1 ≤ 5))

theorem bounded {σ : ℝ} (h : 1 ≤ σ) (p : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Fit D i → |density h i.x * shape (1/σ) i| ≤ C := by
  obtain ⟨c,pc,e⟩ := fifth p (1/σ)
  refine ⟨c*budget h,mul_nonneg pc (budget_pos h).le,?_⟩
  intro i ok
  rw [abs_mul,abs_of_pos (density_pos h _)]
  refine (mul_le_mul_of_nonneg_left (e i ok) (density_pos h _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (decay h _ (by decide : 5 ≤ 6)) pc

#print axioms bounded
end
end DoubleSix.Bell
