import DoubleSix.Search

/-! Select the maximizing player's actions in a positive rational game.
The other player can decide freely at each remaining fork. An exit
denotes the strategy that never offers and passes every offer, which has
absolute payoff at most three current stakes in this application. -/
namespace DoubleSix.Plan
open Piecewise
variable {S : Type}

inductive Tree (S : Type) where
  | prize (q : ℚ)
  | exit
  | later (i : S)
  | add (a b : Tree S)
  | scale (q : ℚ) (a : Tree S)
  | fork (a b : Tree S)

def Legal : Tree S → Prop
  | .prize _ | .exit | .later _ => True
  | .scale q a => 0 ≤ q ∧ Legal a
  | .add a b | .fork a b => Legal a ∧ Legal b

noncomputable def guarantee (u : S → ℝ) : Tree S → ℝ
  | .prize q => q
  | .exit => -3
  | .later i => u i
  | .add a b => guarantee u a + guarantee u b
  | .scale q a => q * guarantee u a
  | .fork a b => min (guarantee u a) (guarantee u b)

noncomputable def risk (h : S → ℝ) : Tree S → ℝ
  | .prize _ | .exit => 0
  | .later i => h i
  | .add a b => risk h a + risk h b
  | .scale q a => q * risk h a
  | .fork a b => max (risk h a) (risk h b)

/-- Finite upper bound on the absolute contributions paid on exit.
Future monitored turns are evaluated separately. -/
noncomputable def cost : Tree S → ℝ
  | .prize q => |(q : ℝ)|
  | .exit => 3
  | .later _ => 0
  | .add a b => cost a + cost b
  | .scale q a => q * cost a
  | .fork a b => max (cost a) (cost b)

def greedy (x : S → ℚ) (k : S → Tree S) : Expr S → Tree S
  | .state i => k i
  | .number q => .prize q
  | .scale q a => .scale q (greedy x k a)
  | .add a b => .add (greedy x k a) (greedy x k b)
  | .pick true a b => .fork (greedy x k a) (greedy x k b)
  | .pick false a b => if Piecewise.read x a ≤ Piecewise.read x b then greedy x k b else greedy x k a

def Bounded (k : Tree S) (v : ℝ) :=
  Legal k ∧ ∀ u : S → ℝ, v ≤ guarantee u k ∧ risk u k = 0

theorem bounded_greedy (x : S → ℚ) (k : S → Tree S) (hk : ∀ i, Bounded (k i) (x i))
    (e : Expr S) (pos : Positive e) : Bounded (greedy x k e) (Piecewise.read x e) := by
  induction e with
  | number => exact ⟨trivial,fun _ => ⟨le_rfl,rfl⟩⟩
  | state i => exact hk i
  | scale q a ih =>
    obtain ⟨legal,h⟩ := ih pos.2
    refine ⟨⟨pos.1,legal⟩,fun u => ?_⟩
    simp only [Piecewise.read,greedy,guarantee,risk,Rat.cast_mul,(h u).2,mul_zero,and_true]
    exact mul_le_mul_of_nonneg_left (h u).1 (Rat.cast_nonneg.mpr pos.1)
  | add a b ha hb =>
    obtain ⟨la,h⟩ := ha pos.1
    obtain ⟨lb,g⟩ := hb pos.2
    refine ⟨⟨la,lb⟩,fun u => ?_⟩
    simp only [Piecewise.read,greedy,guarantee,risk,Rat.cast_add,(h u).2,(g u).2,add_zero,and_true]
    exact add_le_add (h u).1 (g u).1
  | pick low a b ha hb =>
    cases low
    · simp only [greedy,Piecewise.read,Bool.false_eq_true,if_false]
      split
      · rename_i e
        rw [max_eq_right e]
        exact hb pos.2
      · rename_i e
        rw [max_eq_left (le_of_not_ge e)]
        exact ha pos.1
    · obtain ⟨la,h⟩ := ha pos.1
      obtain ⟨lb,g⟩ := hb pos.2
      refine ⟨⟨la,lb⟩,fun u => ?_⟩
      simp only [Piecewise.read,greedy,guarantee,risk,if_true,Rat.cast_min,(h u).2,(g u).2,
        max_self,and_true]
      exact min_le_min (h u).1 (g u).1

variable (p : S → Expr S)

def fallback : ℕ → S → Tree S
  | 0,_ => .exit
  | n+1,s => greedy (Search.horizon p n) (fallback n) (p s)

theorem finite (ok : ∀ i, Positive (p i)) (n : ℕ) (s : S) :
    Bounded (fallback p n s) (Search.horizon p n s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨trivial,fun u => ?_⟩
    simp [fallback,guarantee,risk,Search.horizon]
  | succ n ih =>
    rw [fallback]
    unfold Search.horizon
    rw [Function.iterate_succ_apply']
    exact bounded_greedy _ _ ih _ (ok s)

theorem leave (ok : ∀ i, Positive (p i)) (w : S → ℚ) (n : ℕ)
    (cover : ∀ i, w i ≤ Search.horizon p n i)
    (e : Expr S) (pos : Positive e) :
    Bounded (greedy w (fallback p n) e) (Piecewise.read w e) := by
  apply bounded_greedy _ _ _ _ pos
  intro i
  obtain ⟨leg,h⟩ := finite p ok n i
  exact ⟨leg,fun u => ⟨(Rat.cast_le.mpr (cover i)).trans (h u).1,(h u).2⟩⟩

#print axioms finite
#print axioms leave
end DoubleSix.Plan
