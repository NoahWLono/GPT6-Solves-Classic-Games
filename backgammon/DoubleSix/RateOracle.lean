import DoubleSix.RateAccuracy
import DoubleSix.Compact

/-! Rational price tests on permutation classes. Reuse the verified
finite solver. This is a computability result, not a practical
evaluation of the standard opening. -/
namespace DoubleSix.MatchRate
open DoubleSix.Full DoubleSix.Rules DoubleSix.Exponential DoubleSix.Executable
open DoubleSix.Enumerate (Fifteen)

def payment (A L : ℚ) (p : Bool) (i : ℕ) := if p then L^i else A^i

def contract (h : ℕ) (A L : ℚ) : Rewards (Capped (h+2)) where
  canOffer p c := eligible p c && decide (Cube.stake (decode c) < 2^(if p then h else h+1))
  accepted := accept
  pass p c := payment A L p (Cube.stake (decode c))
  win p c l := payment A L p (Cube.stake (decode c) * Cube.factor l false (decode c))

theorem same_contract (h : ℕ) (A L : ℚ) :
    terms (contract h A L) = book h A L := by
  have payeq : (fun p i => (payment A L p i : ℝ)) = prize A L := by
    funext p i
    cases p <;> simp [payment,prize]
  unfold book menu
  rw [← payeq]
  rfl

theorem invisible (h : ℕ) (A L : ℚ) : Symmetry.Invisible (terms (contract h A L)) := by
  rw [same_contract]
  intro p c a b eq
  simp only [book,menu,layer,factor_perm eq]

def oracle (size : Fifteen) (h : ℕ) (A L : ℚ) : ℚ :=
  let r := contract h A L
  let v := Compact.solve size r (invisible h A L)
  let onFirst (d : Roll) :=
    let s : State (Capped (h+2)) := (initial,decide (d.1<d.2),none)
    after r v s none (checker r v s none d)
  (Cube.opening.map onFirst).sum / 30

theorem oracle_exact (size : Fifteen) (h : ℕ) (A L : ℚ) :
    (oracle size h A L : ℝ) = J h A L := by
  let r := contract h A L
  have same : Compact.solve size r (invisible h A L) = Exact.solve r size := by
    have eq := (Compact.solves size r (invisible h A L)).trans (Exact.solve_correct r size).symm
    funext s
    exact Rat.cast_injective (congrFun eq s : (Compact.solve size r _ s : ℝ) = (Exact.solve r size s : ℝ))
  unfold oracle
  dsimp only
  rw [same]
  change (Exact.opening (contract h A L) size : ℝ) = J h A L
  rw [Exact.opening_correct,same_contract]
  rfl

def passes (size : Fifteen) (k : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1) && decide (oracle size (limit k) ((baseQ k)^p.1) ((baseQ k)^p.2)⁻¹ ≤ 1)

def certifiedList (size : Fifteen) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range (k+1)).flatMap fun i => (List.range (k*k+1)).map fun j => (i,j)).filter
    (passes size k)

theorem certifiedList_iff (size : Fifteen) (k i j : ℕ) :
    (i,j) ∈ certifiedList size k ↔ member (baseQ k) k (k*k) (limit k) i j := by
  have value : (oracle size (limit k) ((baseQ k)^i) ((baseQ k)^j)⁻¹ ≤ 1) ↔
      J (limit k) ((baseQ k:ℝ)^i) ((baseQ k:ℝ)^j)⁻¹ ≤ 1 := by
    have e := oracle_exact size (limit k) ((baseQ k)^i) ((baseQ k)^j)⁻¹
    push_cast at e
    rw [← e]
    exact_mod_cast Iff.rfl
  simp [certifiedList,passes,member,value,Nat.lt_succ_iff,and_assoc,and_left_comm,and_comm]

#print axioms oracle_exact
#print axioms certifiedList_iff
end DoubleSix.MatchRate
