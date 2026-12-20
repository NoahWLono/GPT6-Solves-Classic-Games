import Std

/-! The storage reduction for separated races. This proof concerns the
live indices and recurrence. It is independent of the numeric price type. -/
namespace DoubleSix.Window

structure Order where
  /-- Maximum opposing ordinal compatible with this roller. -/
  bound : Nat → Nat
  down : ∀ {i j}, i ≤ j → bound j ≤ bound i
  symmetric : ∀ {i j}, j ≤ bound i → i ≤ bound j
  edge : Nat → Nat → Prop
  earlier : ∀ {i k}, edge i k → k < i

variable (G : Order)

/-- X(j,k) is needed after stage m if j is unprocessed and some future
parent of k can be paired with j. Zero is handled as a separate boundary. -/
def needed (m j k : Nat) :=
  0 < k ∧ k ≤ m ∧ m < j ∧ ∃ t, m < t ∧ G.edge t k ∧ j ≤ G.bound t

theorem earliest {m j k t : Nat} (later : m < t) (parent : G.edge t k)
    (first : ∀ r, m < r → G.edge r k → t ≤ r) :
    needed G m j k ↔ 0 < k ∧ k ≤ m ∧ m < j ∧ j ≤ G.bound t := by
  constructor
  · rintro ⟨z,a,b,r,l,e,c⟩
    exact ⟨z,a,b,Nat.le_trans c (G.down (first r l e))⟩
  · rintro ⟨z,a,b,c⟩
    exact ⟨z,a,b,t,later,parent,c⟩

theorem only_shrinks {m j k : Nat} (u : needed G (m+1) j k) (l : k ≤ m) :
    needed G m j k := by
  obtain ⟨z,_,h,t,later,e,b⟩ := u
  exact ⟨z,l,by omega,t,by omega,e,b⟩

variable {X : Type}
abbrev Table (X : Type) := Nat → Nat → X

/-- A turn can use any value representation and any exact checker and
cube optimization, provided it reads just its legal children. -/
structure Bellman (G : Order) (X : Type) where
  endPrice : Nat → X
  step : Nat → Nat → (Nat → X) → X
  locality : ∀ i j (a b : Nat → X), (∀ k, G.edge i k → a k = b k) → step i j a = step i j b

variable {G} (B : Bellman G X) (V : Table X)

def valid : Prop :=
  (∀ j, V j 0 = B.endPrice j) ∧
  ∀ i j, 0 < i → 0 < j → j ≤ G.bound i → V i j = B.step i j (V j)

def read (s : Table X) (j k : Nat) := if k = 0 then B.endPrice j else s j k

def horizontal (s : Table X) (i j : Nat) := B.step i j (read B s j)

def vertical (s : Table X) (i j : Nat) :=
  B.step j i (fun k => if i ≤ k then horizontal B s i k else read B s i k)

def kept (s : Table X) (m : Nat) := ∀ j k, needed G m j k → s j k = V j k

variable (eq : valid B V) {s : Table X} {m : Nat} (h : kept (G := G) V s m)

include eq h in
theorem get {t j k : Nat} (future : m < t) (later : m < j) (compat : j ≤ G.bound t)
    (e : G.edge t k) (old : k ≤ m) : read B s j k = V j k := by
  by_cases z : k = 0
  · rw [read,if_pos z,z,eq.1]
  · rw [read,if_neg z]
    exact h _ _ ⟨by omega,old,later,t,future,e,compat⟩

include eq h in
theorem row {j : Nat} (a : m < j) (b : j ≤ G.bound (m+1)) :
    horizontal B s (m+1) j = V (m+1) j := by
  rw [eq.2 _ _ (by omega) (by omega) b]
  apply B.locality
  intro k e
  exact get B V eq h (Nat.lt_succ_self _) a b e (Nat.le_of_lt_succ (G.earlier e))

include eq h in
theorem column {j : Nat} (a : m+1 < j) (b : j ≤ G.bound (m+1)) :
    vertical B s (m+1) j = V j (m+1) := by
  rw [eq.2 _ _ (by omega) (by omega) (G.symmetric b)]
  apply B.locality
  intro k e
  change (if m+1 ≤ k then horizontal B s (m+1) k else read B s (m+1) k) = _
  split
  · have := G.earlier e
    exact row B V eq h (by omega) (by omega)
  · exact get B V eq h (by omega) (by omega) (G.symmetric b) e (by omega)

def publish (s : Table X) (i j k : Nat) :=
  if k = i then vertical B s i j else s j k

include eq h in
theorem advance : kept (G := G) V (publish B s (m+1)) (m+1) := by
  intro j k u
  rw [publish]
  split
  · rename_i e
    subst k
    obtain ⟨_,_,l,t,r,_,c⟩ := u
    exact column B V eq h l (Nat.le_trans c (G.down (by omega)))
  · have := u.2.1
    exact h _ _ (only_shrinks G u (by omega))

/-- Arbitrarily overwriting unneeded entries cannot change the theorem. -/
theorem discard {a b : Table X} (ok : kept (G := G) V a m)
    (copy : ∀ j k, needed G m j k → b j k = a j k) : kept (G := G) V b m :=
  fun j k t => (copy j k t).trans (ok j k t)

#print axioms earliest
#print axioms row
#print axioms column
#print axioms advance
end DoubleSix.Window
