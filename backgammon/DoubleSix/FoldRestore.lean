import DoubleSix.FoldCut

/-!
The directed rounding and width recovery in DFL1.
All prices are biased naturals. A terminal row contains the (known)
price for the player next on roll. This statement concerns abstract
tables, independently of their record order and byte encoding.
-/
namespace DoubleSix.Fold
open DoubleSix.Rules
open DoubleSix.Bear (rolls dice)
open DoubleSix.Factor (solve Price optimal)

abbrev Roll := Nat × Nat

def face (c : Nat) (v : Price) (z : Board) := 2*c - v z.swap

def roll (c : Nat) (v : Price) (b : Board) (r : Roll) :=
  face c v (solve (face c v) b r.1 r.2).2

def step (c : Nat) (up : Bool) (v : Price) (b : Board) :=
  ((rolls.map (roll c v b)).sum + if up then 35 else 0)/36

theorem first_die : ∀ r ∈ rolls, r.1 ∈ dice := by decide +kernel

variable {b : Board} {r : Roll} {c n t : Nat} {up : Bool} {v w : Price}

theorem roll_le (h : ∀ a ∈ moves b r.1 r.2, v a.2.swap = w a.2.swap) :
    roll c v b r ≤ roll c w b r := by
  have a := (optimal (face c v) b r.1 r.2).1
  have le := (optimal (face c w) b r.1 r.2).2 _ a
  unfold roll
  exact Nat.le_trans (Nat.le_of_eq (congrArg (2*c - ·) (h _ a))) le

theorem step_eq (h : ∀ d ∈ dice, ∀ e, ∀ a ∈ moves b d e, v a.2.swap = w a.2.swap) :
    step c up v b = step c up w b := by
  have e : rolls.map (roll c v b) = rolls.map (roll c w b) := by
    apply List.map_congr_left
    intro r hr
    have hv := h r.1 (first_die r hr) r.2
    exact Nat.le_antisymm (roll_le hv) (roll_le fun a ha => (hv a ha).symm)
  rw [step,step,e]

def store (v : Price) (b : Board) := if load b then v b else 0

def gap (c : Nat) (up : Bool) (v : Price) (b : Board) :=
  if up then step c up v b - v b else v b - step c up v b

def Ordered (n c : Nat) (up : Bool) (v : Price) :=
  ∀ b, Valid n b → ¬load b →
    if up then v b ≤ step c up v b else step c up v b ≤ v b

def restore (c : Nat) (up : Bool) (data width : Price) : Nat → Price
  | 0 => data
  | k+1 => fun b => if load b then data b else
      let new := step c up (restore c up data width k) b
      if up then new - width b else new + width b

theorem recover_from {data width : Price}
    (seeds : ∀ z, Valid n z → load z → data z = v z)
    (widths : ∀ z, Valid n z → ¬load z → width z = gap c up v z)
    (a : Ordered n c up v) (hb : Valid n b) (ht : load b ∨ size b < t) :
    restore c up data width t b = v b := by
  induction t generalizing b with
  | zero =>
    have u : load b := ht.resolve_right (Nat.not_lt_zero _)
    simp [restore,u,seeds _ hb u]
  | succ k ih =>
    by_cases u : load b
    · simp [restore,u,seeds _ hb u]
    have we : step c up (restore c up data width k) b = step c up v b := by
      apply step_eq
      intro d hd e y hy
      apply ih (valid_swap (turn_valid hb hy))
      rcases edge u hy hd with hz|hz
      · exact .inl hz
      have := ht.resolve_left u
      right; omega
    have ha := a _ hb u
    simp only [restore,if_neg u,we,widths _ hb u,gap]
    cases up <;> simp at ha ⊢ <;> omega

def decode (c : Nat) (up : Bool) (data width : Price) (b : Board) :=
  restore c up data width (size b+1) b

theorem lossless (a : Ordered n c up v) (hb : Valid n b) :
    decode c up (store v) (gap c up v) b = v b :=
  recover_from (fun _ _ h => if_pos h) (fun _ _ _ => rfl) a hb (.inr (Nat.lt_succ_self _))

theorem injective (a : Ordered n c up v) (a' : Ordered n c up w)
    (s : store v = store w) (g : gap c up v = gap c up w) (hb : Valid n b) :
    v b = w b ∧ step c up v b = step c up w b := by
  have same (z : Board) (hz : Valid n z) : v z = w z := by
    rw [← lossless a hz,s,g,lossless a' hz]
  exact ⟨same _ hb,step_eq fun _ _ _ _ h => same _ (valid_swap (turn_valid hb h))⟩

#print axioms lossless
#print axioms injective
end DoubleSix.Fold
