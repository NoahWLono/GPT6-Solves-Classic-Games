import DoubleSix.Rules
namespace DoubleSix.Cube

abbrev Player := Bool
structure Cube where
  exponent : Nat
  owner : Option Player
deriving Repr, DecidableEq

def center : Cube := ⟨0,none⟩
def stake (c : Cube) := 2^c.exponent
def valid (c : Cube) := c.owner = none ↔ c.exponent = 0

structure Score where
  away : Player → Nat
  used : Bool

def crawford (s : Score) : Prop :=
  s.used = false ∧ (s.away false = 1 ∨ s.away true = 1)
instance (s : Score) : Decidable (crawford s) := by unfold crawford; infer_instance

def Offer (c : Cube) (t : Player) (cap : Option Nat) (matchScore : Option Score) : Prop :=
  (c.owner = none ∨ c.owner = some t) ∧
  (∀ k, cap = some k → c.exponent < k) ∧
  ∀ s, matchScore = some s → ¬crawford s ∧ stake c < s.away t

def take (c : Cube) (roller : Player) : Cube := ⟨c.exponent+1,some (!roller)⟩

theorem take_valid (c : Cube) (t : Player) :
    valid (take c t) ∧ stake (take c t) = 2*stake c ∧ (take c t).owner = some (!t) := by
  simp [valid,stake,take,Nat.pow_succ,Nat.mul_comm]

theorem no_resend (c : Cube) (t : Player) (k : Option Nat) (s : Option Score) :
    ¬Offer (take c t) t k s := by
  intro h
  have o := h.1
  cases t <;> simp [take] at o

theorem offer_bound {c : Cube} {t : Player} {k : Option Nat} {s : Score} {L : Nat}
    (h : Offer c t k (some s)) (m : s.away t ≤ L) :
    ¬crawford s ∧ stake (take c t) < 2*L := by
  obtain ⟨nc,live⟩ := h.2.2 s rfl
  rw [(take_valid _ _).2.1]
  exact ⟨nc,by omega⟩

def factor (loser : Rules.Side) (jacoby : Bool) (c : Cube) : Nat :=
  if 0 ∈ loser ∨ (jacoby ∧ c.owner = none) then 1
  else if loser.any (fun i => 19 ≤ i) then 3 else 2

theorem ordinary (l : Rules.Side) (c : Cube) :
    factor l false c =
    if 0 ∈ l then 1 else if ∃ i ∈ l, 19 ≤ i then 3 else 2 := by
  simp [factor,List.any_eq_true]

theorem jacoby (l : Rules.Side) : factor l true center = 1 := by simp [factor,center]

def nextScore (s : Score) (t : Player) (points : Nat) : Score :=
  ⟨fun p => if p=t then s.away p - points else s.away p, s.used || decide (crawford s)⟩

theorem stays_post {s : Score} (h : s.used = true ∨ crawford s) (t : Player) (p : Nat) :
    (nextScore s t p).used = true ∧ ¬crawford (nextScore s t p) := by
  have b : (nextScore s t p).used = true := by
    simp only [nextScore,Bool.or_eq_true,decide_eq_true_eq]
    exact h
  simp [b,crawford]

def remaining (s : Score) := s.away false + s.away true

theorem award_reduces {s : Score} {p : Nat} (t : Player) (pos : 0 < p)
    (cont : p < s.away t) : remaining (nextScore s t p) < remaining s := by
  cases t <;> simp [remaining,nextScore] <;> omega

/-- A pass ends this game at the old stake. A take returns the same roller
to chance without another cube decision. -/
inductive Response | accept | pass
inductive Outcome | roll (t : Player) (c : Cube) | award (winner : Player) (points : Nat)

def respond (t : Player) (c : Cube) : Response → Outcome
  | .accept => .roll t (take c t)
  | .pass => .award t (stake c)

theorem response_spec (t : Player) (c : Cube) :
    respond t c .pass = .award t (stake c) ∧
    respond t c .accept = .roll t ⟨c.exponent+1,some (!t)⟩ := ⟨rfl,rfl⟩

def opening := ([1,2,3,4,5,6] : List Nat).flatMap fun i =>
  ([1,2,3,4,5,6] : List Nat).filterMap fun j => if i=j then none else some (i,j)

theorem opening_mass : opening.Nodup ∧ opening.length = 30 ∧
    (opening.filter fun r => r.1 > r.2).length = 15 ∧
    (opening.filter fun r => r.2 > r.1).length = 15 := by decide +kernel

end DoubleSix.Cube
