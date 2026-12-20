import DoubleSix.HomeMenu

/-! Integer arithmetic for a decisive game and a one-away leader at
center after Crawford. Win probabilities have denominator twice h.
A win entry above that denominator marks an omitted pair. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena
open DoubleSix.Bear (rolls)

structure Book extends Chart where
  count : Nat
  h : Nat
  win : Nat → Nat → Nat
  lead : Nat → Nat → Nat

namespace Book
variable (w : Book)

def known (i j : Nat) := i < w.count ∧ j < w.count ∧ w.win i j ≤ 2*w.h
instance (i j) : Decidable (w.known i j) := by unfold known; infer_instance

def price (j k : Nat) := if k=0 then 2*w.h else 2*w.h - w.win j k

def amount (clip : Bool) (j k : Nat) :=
  if clip then max w.h (w.price j k) else w.price j k

def target (clip : Bool) (i j : Nat) (r : Roll) :=
  ((w.menu i r).map (w.amount clip j)).foldr max 0

def total (clip : Bool) (i j : Nat) :=
  (rolls.map (w.target clip i j)).sum

def correct (i j : Nat) :=
  (∀ r ∈ rolls, ∀ k ∈ w.menu i r, k=0 ∨ w.known j k) ∧
    w.total false i j = 36*w.win i j ∧ w.total true i j = 36*w.lead i j

instance (i j) : Decidable (w.correct i j) := by unfold correct; infer_instance

structure Check : Prop where
  pos : 0 < w.h
  moves : ∀ i, i < w.count → ∀ r ∈ rolls, Covers w.toChart i r
  values : ∀ i j, w.known i j → w.correct i j

theorem peak (l : List Nat) (ne : l ≠ []) :
    l.foldr max 0 ∈ l ∧ ∀ k ∈ l, k ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l=[]
    · simp [h]
    obtain ⟨m,b⟩ := ih h
    rw [List.foldr_cons]
    constructor
    · rcases max_choice a (l.foldr max 0) with e|e
      · rw [e]; exact List.mem_cons_self
      rw [e]; exact List.mem_cons_of_mem _ m
    intro k u
    rcases List.mem_cons.mp u with rfl|u
    · exact le_max_left _ _
    exact le_max_of_le_right (b _ u)

theorem chosen {i : Nat} (clip : Bool) (j : Nat) {r : Roll} (ne : w.menu i r ≠ []) :
    (∃ k ∈ w.menu i r, w.amount clip j k = w.target clip i j r) ∧
    ∀ k ∈ w.menu i r, w.amount clip j k ≤ w.target clip i j r := by
  obtain ⟨m,b⟩ := peak ((w.menu i r).map (w.amount clip j)) (by simpa using ne)
  exact ⟨List.mem_map.mp m,fun k hk => b _ (List.mem_map.mpr ⟨k,hk,rfl⟩)⟩

noncomputable def mark (p : Bool) (v : Nat) : ℝ :=
  sign p * (((v:ℝ)-w.h)/w.h)

variable {w} (good : w.Check)

include good
theorem full (p : Bool) : w.mark p (2*w.h) = sign p := by
  have pos : (0:ℝ) < w.h := Nat.cast_pos.mpr good.pos
  unfold mark
  push_cast
  rw [show (2:ℝ)*w.h-w.h=w.h by ring,div_self pos.ne',mul_one]

omit good

theorem compare (p : Bool) {a b : Nat} (h : a ≤ b) :
    if p then w.mark p b ≤ w.mark p a else w.mark p a ≤ w.mark p b := by
  have e : ((a:ℝ)-w.h)/w.h ≤ ((b:ℝ)-w.h)/w.h :=
    div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)
  cases p <;> simp [mark,sign,e]

theorem mean (p : Bool) (f : Roll → Nat) (v : Nat) (e : (rolls.map f).sum = 36*v) :
    (rolls.map (fun r => w.mark p (f r))).sum / 36 = w.mark p v := by
  have g (l : List Roll) : (l.map (fun r => w.mark p (f r))).sum =
      sign p * ((((l.map f).sum:Nat):ℝ)-l.length*(w.h:ℝ))/w.h := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      rw [mark]
      push_cast
      ring
  rw [g,e,Bear.mass.1,mark]
  push_cast
  ring

end Book
end DoubleSix.Endgame
