import Std

/-!
Small bear-off kernel. A side is the pair of distances of its remaining
checkers padded on the left by zeros, with the smaller distance first.
An exhausted side stays empty while consuming residual dice. This convention
is only used to compute endpoints, never to report move traces.
-/
namespace DoubleSix.Bear
abbrev Side := Nat × Nat

def legal (s : Side) : Prop := s.1 ≤ s.2 ∧ s.2 ≤ 6
def live (s : Side) : Prop := legal s ∧ 0 < s.2

instance (s : Side) : Decidable (legal s) := by unfold legal; infer_instance
instance (s : Side) : Decidable (live s) := by unfold live; infer_instance

def sort (x y : Nat) : Side := (min x y, max x y)
def rank (s : Side) : Nat := s.2 * (s.2+1) / 2 + s.1

def step (s : Side) (d : Nat) : List Side :=
  if d ≤ s.1 then [(s.1-d,s.2),sort s.1 (s.2-d)]
  else [sort s.1 (s.2-d)]

/-- Declarative one-die relation, including exhausted-side padding. -/
def Rule (s : Side) (d : Nat) (t : Side) : Prop :=
  (d ≤ s.1 ∧ t = (s.1-d, s.2)) ∨
  (d ≤ s.2 ∧ t = sort s.1 (s.2-d)) ∨
  (s.2 < d ∧ t = (0,s.1))

theorem step_iff (s t : Side) (d : Nat) : t ∈ step s d ↔ Rule s d t := by
  unfold step Rule
  split <;> by_cases h : d ≤ s.2
  · simp [h, *, Nat.not_lt.mpr h]
  · have e : s.2 - d = 0 := by omega
    simp [h, *, e, sort, Nat.lt_of_not_ge h]
  · simp [h, *, Nat.not_lt.mpr h]
  · have e : s.2 - d = 0 := by omega
    simp [h, *, e, sort, Nat.lt_of_not_ge h]

theorem step_progress {s t : Side} {d : Nat} (hs : legal s) (hd : 0 < d)
    (h : t ∈ step s d) : legal t ∧ (s.2 = 0 ∧ t.2 = 0 ∨ t.1+t.2 < s.1+s.2) := by
  unfold legal at *
  rw [step_iff] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp only [sort] <;> omega

def twice (s : Side) (d e : Nat) := (step s d).flatMap fun t => step t e

def ends (s : Side) (d e : Nat) : List Side :=
  if d = e then (twice s d d).flatMap fun t => twice t d d
  else twice s d e ++ twice s e d

theorem swapped (s t : Side) (d e : Nat) : t ∈ ends s d e ↔ t ∈ ends s e d := by
  by_cases h : d = e
  · subst e; rfl
  · simp [ends,h,Ne.symm h,or_comm]

def sides : List Side := (List.range 7).flatMap fun j => (List.range (j+1)).map (·,j)
def playing := sides.filter fun s => 0 < s.2

theorem covered (s : Side) : s ∈ sides ↔ legal s := by
  rcases s with ⟨x,y⟩
  simp [sides, legal, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,hy,_,hx,rfl,rfl⟩; exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨y,hy,x,hx,rfl,rfl⟩

theorem playing_iff (s : Side) : s ∈ playing ↔ live s := by
  simp [playing, covered, live]

theorem rank_inj {s t : Side} (hs : legal s) (ht : legal t) (h : rank s = rank t) :
    s = t := by
  have aux : ∀ a ∈ sides, ∀ b ∈ sides, rank a = rank b → a = b := by decide +kernel
  exact aux s ((covered _).mpr hs) t ((covered _).mpr ht) h

def dice := [1,2,3,4,5,6]
def rolls := dice.flatMap fun d => dice.map (d,·)
theorem mass : rolls.length = 36 ∧ rolls.Nodup := by decide +kernel

def scale := 36^10
abbrev Values := Side → Side → Nat

def best (v : Values) (a b : Side) (de : Nat × Nat) : Nat :=
  ((ends a de.1 de.2).map (v b)).foldr min scale

def check (v : Values) (a b : Side) : Bool :=
  decide (36 * v a b + (rolls.map (best v a b)).sum = 36 * scale ∧ v a b ≤ scale)
end DoubleSix.Bear
