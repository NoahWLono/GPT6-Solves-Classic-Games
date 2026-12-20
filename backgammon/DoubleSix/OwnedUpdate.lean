import DoubleSix.Alternate

/-! The second sweep may reuse the already rounded first sweep as its
take value. Give a finite guarantee from just the comparisons made so far. -/
namespace DoubleSix.Owned
open DoubleSix.Unlimited DoubleSix.Full

noncomputable def priced (r : Bool) (v a : ℝ) :=
  if r then min v (max (-1) (2*a)) else max v (min 1 (2*a))

theorem priced_mono {v w a b : ℝ} (r : Bool) (h : v ≤ w) (g : a ≤ b) :
    priced r v a ≤ priced r w b := by
  have p := mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)
  cases r
  · exact max_le_max h (min_le_min le_rfl p)
  · exact min_le_min h (max_le_max le_rfl p)

variable {k : ℕ} {j p : Bool} {x y : Node → ℝ}

theorem other (j : Bool) (x : Node → ℝ) (v : Position) (p : Bool) :
    F j x (v,p,some (!p)) = R j x (v,p,some (!p)) := by
  cases p <;> simp [F,mayOffer]

theorem same (j : Bool) (x : Node → ℝ) (v : Position) (p : Bool) :
    F j x (v,p,some p) =
      priced p (R j x (v,p,some p)) (R j x (v,p,some (!p))) := by
  simp [F,mayOffer,afterTake,priced]

def Lower (j : Bool) (x y : Node → ℝ) (v : Position) (r : Bool) :=
  y (v,r,some (!r)) ≤ R j x (v,r,some (!r)) ∧
  y (v,r,some r) ≤ priced r (R j x (v,r,some r)) (y (v,r,some (!r)))

def Upper (j : Bool) (x y : Node → ℝ) (v : Position) (r : Bool) :=
  R j x (v,r,some (!r)) ≤ y (v,r,some (!r)) ∧
  priced r (R j x (v,r,some r)) (y (v,r,some (!r))) ≤ y (v,r,some r)

theorem owners {p i : Bool} (h : i ≠ p) : i = !p := by cases p <;> cases i <;> simp_all

theorem first (h : ∀ v : Position, Tray k v.val → Lower j x y v p) :
    RowLE k p y (F j x) := by
  intro v hv i
  obtain ⟨a,b⟩ := h v hv
  by_cases e : i = p
  · rw [e,same]
    exact b.trans (priced_mono p le_rfl a)
  · rw [owners e,other]
    exact a

theorem second (h : ∀ v : Position, Tray k v.val → Upper j x y v p) :
    RowLE k p (F j x) y := by
  intro v hv i
  obtain ⟨a,b⟩ := h v hv
  by_cases e : i = p
  · rw [e,same]
    exact (priced_mono p le_rfl a).trans b
  · rw [owners e,other]
    exact a

def Coupled (k : ℕ) (j p : Bool) (x y : Node → ℝ) :=
  ∀ v : Position, Tray k v.val → Lower j x y v (!p) ∧ Upper j x y v p

theorem directed (h : Coupled k j p x y) : Directed k j p x y := by
  unfold Directed Tracks
  rw [Bool.not_not]
  exact ⟨first (fun v t => (h v t).1),second (fun v t => (h v t).2)⟩

theorem finite {z : ℕ → Node → ℝ} (seed : z 0 = start k) {n : ℕ}
    (valid : ∀ i < n, Coupled k j (phase i) (z i) (z (i+1))) (fx : F j x = x) :
    Tracks k (phase n) x x (z n) := by
  induction n with
  | zero =>
    rw [seed]
    exact ⟨fun v h i => (bounds fx v h false i).1,fun v h i => (bounds fx v h true i).2⟩
  | succ n ih =>
    have a := advance (ih fun i t => valid i (by omega)) (directed (valid n (by omega)))
    rw [fx] at a
    exact a

theorem pair {z : ℕ → Node → ℝ} (seed : z 0 = start k) {n : ℕ}
    (valid : ∀ i ≤ n, Coupled k j (phase i) (z i) (z (i+1))) (fx : F j x = x) :
    (RowLE k (phase n) (z n) x ∧ RowLE k (phase n) x (z (n+1))) ∧
    (RowLE k (!(phase n)) (z (n+1)) x ∧ RowLE k (!(phase n)) x (z n)) := by
  have a := finite seed (n:=n) (fun i h => valid i h.le) fx
  have b := finite seed (n:=n+1) (fun i h => valid i (by omega)) fx
  rw [phase] at b
  unfold Tracks at b
  rw [Bool.not_not] at b
  exact ⟨⟨a.1,b.2⟩,b.1,a.2⟩

#print axioms directed
#print axioms pair
end DoubleSix.Owned
