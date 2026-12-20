import DoubleSix.HomeSeal

/-! The basic packed recurrence moves its window by composing functions.
Index from the high end instead so no projection acquires a long closure. -/
namespace DoubleSix.Endgame
open DoubleSix.Lanes

def scatter (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scatter b f n + (f n <<< (b*n))

theorem scatter_eq (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : scatter b f n = pack b n f := by
  have last (m : ℕ) (g : ℕ → ℕ) :
      pack b (m+1) g = pack b m g + g m * 2^(b*m) := by
    induction m generalizing g with
    | zero => simp [pack]
    | succ m ih =>
      rw [pack,ih,show b*(m+1) = b*m+b by ring,pow_add]
      conv => rhs; lhs; rw [pack]
      ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scatter, Nat.shiftLeft_eq, ih, last]

variable (w : Steps) (b q : ℕ) (c : ℕ → ℕ)
def Steps.fast (lo n : ℕ) :=
  ∀ i < n, w.local_check (lo+i) ∧
    (0 < lo+i → (w.sheet b q c).vector (lo+i) =
      36 * scatter (b+1) (fun j => (w.sheet b q c).single (lo+i) (j+1)) w.n)

instance (lo n : ℕ) : Decidable (w.fast b q c lo n) := by unfold Steps.fast; infer_instance

theorem Steps.segment_of_fast {w : Steps} {b q : ℕ} {c : ℕ → ℕ} {lo n : ℕ}
    (h : w.fast b q c lo n) : w.segment b q c lo n := by
  intro i hi
  obtain ⟨x,y⟩ := h i hi
  refine ⟨x,fun p => ?_⟩
  have z := y p
  rw [scatter_eq] at z
  exact z

#print axioms Steps.segment_of_fast
end DoubleSix.Endgame
