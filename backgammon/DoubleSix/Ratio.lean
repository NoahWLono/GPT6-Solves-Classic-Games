import DoubleSix.Stochastic
import Mathlib.Topology.Sequences

/-! Multiplicative version of the directed sup distance. On a positive
box it encodes the order, is continuous, and controls convergence.
No analytic estimates for logarithms are needed. -/
namespace DoubleSix.Orbit
open Filter Topology Function

abbrev V := Fin 6 → ℝ
def Pos (x : V) := ∀ i, 0 < x i
noncomputable def ratio (x y : V) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => x i / y i)

variable {x y z : V}

theorem hit (x y : V) : ∃ i, ratio x y = x i / y i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i / y i)
  exact ⟨i,e⟩

theorem price (x y : V) (i) : x i / y i ≤ ratio x y :=
  Finset.le_sup' (fun i => x i / y i) (Finset.mem_univ i)

theorem bound (x : V) (hy : Pos y) (i) : x i ≤ ratio x y * y i :=
  (div_le_iff₀ (hy i)).mp (price x y i)

theorem positive (hx : Pos x) (hy : Pos y) : 0 < ratio x y :=
  (div_pos (hx 0) (hy 0)).trans_le (price _ _ 0)

theorem best {a : ℝ} (hy : Pos y) (h : ∀ i, x i ≤ a * y i) : ratio x y ≤ a := by
  obtain ⟨i,e⟩ := hit x y
  rw [e]
  exact (div_le_iff₀ (hy i)).mpr (h i)

theorem order (hy : Pos y) : ratio x y ≤ 1 ↔ x ≤ y := by
  constructor
  · intro h i
    exact (div_le_one (hy i)).mp ((price x y i).trans h)
  intro h
  exact best hy fun i => by simpa using h i

theorem self (hx : Pos x) : ratio x x = 1 := by
  obtain ⟨i,e⟩ := hit x x
  exact e.trans (div_self (hx i).ne')

theorem triangle (hx : Pos x) (hy : Pos y) (hz : Pos z) :
    ratio x z ≤ ratio x y * ratio y z := by
  apply best hz
  intro i
  rw [mul_assoc]
  exact (bound x hy i).trans (mul_le_mul_of_nonneg_left (bound y hz i) (positive hx hy).le)

theorem chained (hx : Pos x) (hy : Pos y) (hz : Pos z) (i)
    (a : ratio x y = x i / y i) (b : ratio y z = y i / z i) :
    ratio x z = ratio x y * ratio y z := by
  refine (triangle hx hy hz).antisymm ?_
  rw [a,b,div_mul_div_cancel₀ (hy i).ne']
  exact price x z i

theorem split_hit (hx : Pos x) (hy : Pos y) (hz : Pos z) (i)
    (eq : ratio x z = ratio x y * ratio y z)
    (a : ratio x z = x i / z i) : ratio x y = x i / y i := by
  refine le_antisymm ?_ (price _ _ _)
  by_contra! g
  have b := mul_lt_mul_of_pos_right g (positive hy hz)
  rw [← eq,a,← div_mul_div_cancel₀ (a:=x i) (c:=z i) (hy i).ne'] at b
  exact not_le.mpr b (mul_le_mul_of_nonneg_left (price _ _ _) (div_pos (hx i) (hy i)).le)

theorem sup_limit {A : Type} {l : Filter A} {u : A → V} {v : V} (h : Tendsto u l (𝓝 v))
    (s : Finset (Fin 6)) (ne : s.Nonempty) :
    Tendsto (fun n => s.sup' ne (u n)) l (𝓝 (s.sup' ne v)) := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ne)
  | @insert i s _ ih =>
    have a := tendsto_pi_nhds.mp h i
    by_cases e : s.Nonempty
    · simp only [Finset.sup'_insert e]
      exact a.max (ih e)
    · have eq := Finset.not_nonempty_iff_eq_empty.mp e
      subst s
      simpa using a

theorem limit {A : Type} {l : Filter A} {u v : A → V}
    (a : Tendsto u l (𝓝 x)) (b : Tendsto v l (𝓝 y)) (hy : Pos y) :
    Tendsto (fun n => ratio (u n) (v n)) l (𝓝 (ratio x y)) := by
  have h : Tendsto (fun n i => u n i / v n i) l (𝓝 (fun i => x i / y i)) :=
    tendsto_pi_nhds.mpr fun i =>
      (tendsto_pi_nhds.mp a i).div (tendsto_pi_nhds.mp b i) (hy i).ne'
  exact sup_limit h _ _

theorem approach {A : Type} {l : Filter A} {u : A → V} (hx : Pos x)
    (hu : ∀ i, Pos (u i))
    {a b : A → ℝ} (ha : Tendsto a l (𝓝 1)) (hb : Tendsto b l (𝓝 1))
    (fwd : ∀ n, ratio (u n) x ≤ a n) (rev : ∀ n, ratio x (u n) ≤ b n) :
    Tendsto u l (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have bl : Tendsto (fun n => x i / b n) l (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x:=x i) (f:=l)).div hb one_ne_zero
  have bu : Tendsto (fun n => a n * x i) l (𝓝 (x i)) := by
    simpa using ha.mul_const (x i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le bl bu
  · intro n
    rw [div_le_iff₀' ((positive hx (hu n)).trans_le (rev n))]
    exact (bound x (hu n) i).trans (mul_le_mul_of_nonneg_right (rev n) (hu n i).le)
  · intro n
    exact (bound (u n) hx i).trans (mul_le_mul_of_nonneg_right (fwd n) (hx i).le)

end DoubleSix.Orbit
