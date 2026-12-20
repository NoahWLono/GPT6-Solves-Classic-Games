import DoubleSix.FoldBias

/-!
Lossless compression of score tables with multiple cube contexts.
Each column is in the roller's signs, plus a bias. False indexes the
lower endpoint and true the upper. An accepted offer takes a price
from an earlier column of the same board. On a checker move the two
orientations and the upper/lower roles are exchanged.
-/
namespace DoubleSix.Fold.Score
open DoubleSix.Rules
open DoubleSix.Factor (Price)

abbrev Table := Nat → Bool → Price

structure Plan where
  fields : Nat
  bias : Nat
  other : Nat → Nat
  take : Nat → Option Nat
  /-- From a taken quote in biased units to the value of offering,
  including scaling for money and the minimum with the pass amount. -/
  quote : Nat → Bool → Nat → Nat
  opposite : ∀ i, i < fields → other i < fields
  earlier : ∀ i j, i < fields → take i = some j → j < i

def update (p : Plan) (v : Table) (i : Nat) (hi : Bool) (b : Board) :=
  let r := step p.bias hi (v (p.other i) (!hi)) b
  match p.take i with
  | none => r
  | some j => max r (p.quote i hi (v j hi b))

def slack (p : Plan) (v : Table) (i : Nat) (hi : Bool) (b : Board) :=
  if hi then v i hi b - update p v i hi b else update p v i hi b - v i hi b

def rank (p : Plan) (b : Board) (i : Nat) := size b * p.fields + i

variable {p : Plan} {v w : Table} {n i j t : Nat} {b z : Board} {hi : Bool}

theorem before (lt : size z < size b) (k : j < p.fields) :
    rank p z j < rank p b i := by
  have h := Nat.mul_le_mul_right p.fields (show size z + 1 ≤ size b from lt)
  rw [Nat.succ_mul] at h
  unfold rank
  omega

theorem unique_step (ok : Valid n b) (lt : i < p.fields) (live : ¬load b)
    (eq : ∀ j, j < p.fields → ∀ t z, Valid n z → (load z ∨ rank p z j < rank p b i) →
      v j t z = w j t z) :
    update p v i hi b = update p w i hi b := by
  have r : step p.bias hi (v (p.other i) (!hi)) b = step p.bias hi (w (p.other i) (!hi)) b := by
    apply step_eq
    intro d hd e u hu
    have o := p.opposite i lt
    apply eq _ o _ _ (valid_swap (turn_valid ok hu))
    exact (edge live hu hd).imp_right fun h => before h o
  simp only [update,r]
  cases h : p.take i with
  | none => rfl
  | some j =>
    have m := p.earlier i j lt h
    dsimp only
    rw [eq j (Nat.lt_trans m lt) hi b ok (.inr (by unfold rank; omega))]

def Fits (p : Plan) (n : Nat) (v : Table) :=
  ∀ i, i < p.fields → ∀ (hi : Bool) b, Valid n b →
    (if hi then update p v i hi b ≤ v i hi b else v i hi b ≤ update p v i hi b) ∨ load b

def Small (p : Plan) (n : Nat) (v : Table) :=
  ∀ i, i < p.fields → ∀ b, Valid n b → ¬finished b →
    if seed b then v i false b ≤ v i true b ∧ v i false b < 2^64 ∧
        v i true b - v i false b < 65536
    else ∀ hi, slack p v i hi b < 65536

local instance decFinished (z : Board) : Decidable (finished z) := by
  unfold finished active
  infer_instance

def words (p : Plan) (v : Table) (i : Nat) (hi : Bool) (b : Board) : Nat :=
  if finished b then v i hi b
  else if seed b then
    if hi then (v i true b - v i false b).toUInt16.toNat else (v i false b).toUInt64.toNat
  else (slack p v i hi b).toUInt16.toNat

def saved (data : Table) (i : Nat) (hi : Bool) (b : Board) :=
  if finished b then data i hi b else if hi then data i false b + data i true b
  else data i false b

theorem saved_eq (width : Small p n v) (ok : Valid n b) (lt : i < p.fields)
    (live : load b) : saved (words p v) i hi b = v i hi b := by
  by_cases f : finished b
  · simp [saved,words,f]
  have a := live.resolve_left f
  have q := width i lt _ ok f
  rw [if_pos a] at q
  obtain ⟨g,h,r⟩ := q
  cases hi <;> simp [saved,words,a,f,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt r] <;> omega

theorem unsaved_eq (width : Small p n v) (ok : Valid n b) (lt : i < p.fields)
    (live : ¬load b) : words p v i hi b = slack p v i hi b := by
  have f : ¬finished b := fun h => live (.inl h)
  have s : ¬seed b := fun h => live (.inr h)
  have q := width i lt _ ok f
  rw [if_neg s] at q
  simp [words,f,s,Nat.mod_eq_of_lt (q hi)]

def restore (p : Plan) (data : Table) : Nat → Table
  | 0 => saved data
  | k+1 => fun i hi b =>
    if load b then saved data i hi b else
      let r := update p (restore p data k) i hi b
      if hi then r + data i hi b else r - data i hi b

theorem decode (ok : Valid n b) (lt : i < p.fields)
    (bound : Fits p n v) (width : Small p n v)
    (fuel : load b ∨ rank p b i < t) : restore p (words p v) t i hi b = v i hi b := by
  induction t generalizing i hi b with
  | zero => exact saved_eq width ok lt (fuel.resolve_right (Nat.not_lt_zero _))
  | succ k ih =>
    by_cases s : load b
    · simpa only [restore,if_pos s] using saved_eq (hi:=hi) width ok lt s
    have small := fuel.resolve_left s
    have r : update p (restore p (words p v) k) i hi b = update p v i hi b := by
      apply unique_step ok lt s
      intro j hj t z hz q
      exact ih hz hj (q.imp_right fun l => by omega)
    have w := (bound i lt hi b ok).resolve_right s
    simp only [restore,if_neg s,r,unsaved_eq width ok lt s,slack]
    cases hi <;> simp at w ⊢ <;> omega

theorem roundtrip (ok : Valid n b) (lt : i < p.fields) (bound : Fits p n v)
    (width : Small p n v) :
    restore p (words p v) (rank p b i + 1) i hi b = v i hi b :=
  decode ok lt bound width (.inr (Nat.lt_succ_self _))

#print axioms unique_step
#print axioms roundtrip
end DoubleSix.Fold.Score
