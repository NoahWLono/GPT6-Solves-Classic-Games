import DoubleSix.Canonical

/-! Check one row per unlabeled position. The expanded value, queried
through a key, solves every equation of the original ordered-slot game. -/
namespace DoubleSix.Compact
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Executable
open DoubleSix.Symmetry DoubleSix.Canonical
open DoubleSix.Enumerate (Fifteen fromCode)

variable {k : ℕ} (size : Fifteen) (r : Rewards (Capped k))

def load (k : ℕ) (n : ℕ) : Vector (Capped k) := fun s =>
  fromCode (domain size k) n (state s)

theorem invisible (n : ℕ) : Invariant (embed (load size k n)) := by
  intro a b h p c
  simp only [embed,load,state,key.mpr h]

def check (n : ℕ) : Bool :=
  let x := load size k n
  (domain size k).all (fun s => decide (step r x s = x s))

theorem sound (vis : Invisible (terms r)) {n : ℕ} (ok : check size r n = true) :
    embed (load size k n) = value _ (game (terms r)) := by
  simp only [check,List.all_eq_true,decide_eq_true_eq] at ok
  apply (unique _ _).unique _ (equation _ _)
  have inv := invisible (k:=k) size n
  have stable := Symmetry.step vis inv
  funext s
  rw [← apply_key stable s,← apply_key inv s,← exact_step]
  exact congrArg (fun q : ℚ => (q : ℝ)) (ok _ (contains _ _ _))

theorem succeeds (vis : Invisible (terms r)) : ∃ n, check size r n = true := by
  obtain ⟨v,h⟩ := Rational.rational_vector r
  have inv : Invariant (embed v) := by rw [h]; exact value_eq vis
  let n := Encodable.encode ((domain size k).map v)
  have eq : load size k n = v := by
    funext s
    simp only [load,fromCode,n,Encodable.encodek,Option.getD_some]
    rw [Enumerate.read_tabulation _ _ _ (contains size k s)]
    exact Rat.cast_injective (apply_key inv s : (v (state s) : ℝ) = (v s : ℝ))
  refine ⟨n,?_⟩
  simp only [check,eq,List.all_eq_true,decide_eq_true_eq]
  have fixed : embed (step r v) = embed v := by rw [exact_step,h,equation]
  exact fun s _ => Rat.cast_injective (congrFun fixed s : (step r v s : ℝ) = (v s : ℝ))

def solve (vis : Invisible (terms r)) : Vector (Capped k) :=
  load size k (Nat.find (succeeds size r vis))

theorem solves (vis : Invisible (terms r)) :
    embed (solve size r vis) = value _ (game (terms r)) :=
  sound size r vis (Nat.find_spec (succeeds size r vis))

theorem ordinary (k : ℕ) (j : Bool) : Invisible (terms (cash k j)) := by
  rw [cash_terms]
  intro p c a b h
  simp only [money,Full.layer,factor_perm h]

def moneySolve (k : ℕ) (j : Bool) := solve size (cash k j) (ordinary k j)

theorem money_exact (k : ℕ) (j : Bool) :
    embed (moneySolve size k j) = value _ (game (money k j)) := by
  rw [moneySolve,solves,cash_terms]

theorem match_vis (k : ℕ) (s : Cube.Score) (aw : Bool → ℕ → ℚ) :
    Invisible (terms (Exact.matchTerms k s aw)) := by
  intro p c a b h
  simp only [Exact.match_coe,matchLayer,Full.layer,factor_perm h]

def matchSolve (k : ℕ) (s : Cube.Score) (aw : Bool → ℕ → ℚ) :=
  solve size (Exact.matchTerms k s aw) (match_vis k s aw)

theorem match_layer_exact (k : ℕ) (s : Cube.Score) (aw : Bool → ℕ → ℚ) :
    embed (matchSolve size k s aw) =
      value _ (game (matchLayer k s (fun p x => ↑(aw p x)))) := by
  rw [matchSolve,solves,Exact.match_coe]

#print axioms sound
#print axioms succeeds
#print axioms money_exact
#print axioms match_layer_exact
end DoubleSix.Compact
