import Std

namespace ClassicGames.Checkers.DenseRank

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n+n

def tetra : Nat → Nat
  | 0 => 0
  | n+1 => tetra n+tri n

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases h' : a ≤ b
    · have := ih h'
      simp [tri]; omega
    · have : a = b+1 := by omega
      simp [this]

theorem tetra_mono {a b : Nat} (h : a ≤ b) : tetra a ≤ tetra b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases h' : a ≤ b
    · have := ih h'
      simp [tetra]; omega
    · have : a = b+1 := by omega
      simp [this]

def kingRank (a b c : Nat) : Nat := a+tri b+tetra c

theorem kingRank_high {a b c : Nat} (ab : a < b) (bc : b < c) :
    kingRank a b c < tetra (c+1) := by
  have ub := tri_mono (a := b+1) (b := c) (by omega)
  simp [tri] at ub
  simp [kingRank,tetra]
  omega

theorem kingRank_lt {a b c : Nat} (ab : a < b) (bc : b < c) (c30 : c < 30) :
    kingRank a b c < 4060 := by
  have hi := kingRank_high ab bc
  have m := tetra_mono (a := c+1) (b := 30) (by omega)
  have hv : tetra 30 = 4060 := by decide +kernel
  omega

theorem kingRank_inj {a b c x y z : Nat} (ab : a < b) (bc : b < c)
    (xy : x < y) (yz : y < z) (same : kingRank a b c = kingRank x y z) :
    a = x ∧ b = y ∧ c = z := by
  have hc : c = z := by
    rcases Nat.lt_trichotomy c z with h|h|h
    · have h1 := kingRank_high ab bc
      have h2 := tetra_mono (a := c+1) (b := z) (by omega)
      have h3 : tetra z ≤ kingRank x y z := by simp [kingRank]
      omega
    · exact h
    · have h1 := kingRank_high xy yz
      have h2 := tetra_mono (a := z+1) (b := c) (by omega)
      have h3 : tetra c ≤ kingRank a b c := by simp [kingRank]
      omega
  subst z
  have hb : b = y := by
    simp only [kingRank] at same
    rcases Nat.lt_trichotomy b y with h|h|h
    · have h1 := tri_mono (a := b+1) (b := y) (by omega)
      simp [tri] at h1
      omega
    · exact h
    · have h1 := tri_mono (a := y+1) (b := b) (by omega)
      simp [tri] at h1
      omega
  subst y
  simp [kingRank] at same
  simp [same]

/-- Check exactly the range in which the Python cache uses closed formulas. -/
theorem cache_formulas : ∀ n : Fin 31,
    tri n = n.val*(n.val-1)/2 ∧ tetra n = n.val*(n.val-1)*(n.val-2)/6 := by
  decide +kernel

def start (r : Nat) : Nat := 28*r - (r-4)
def whiteRank (r w : Nat) : Nat := w-4 - if 4 ≤ r ∧ r < w then 1 else 0
def manRank (r w : Nat) : Nat := start r + whiteRank r w

theorem manRank_bounds {r w : Nat} (r28 : r < 28) (w4 : 4 ≤ w) (w32 : w < 32) (_distinct : r ≠ w) :
    start r ≤ manRank r w ∧ manRank r w < start (r+1) := by
  constructor
  · simp [manRank]
  · unfold manRank start whiteRank
    split <;> omega

theorem start_mono {x y : Nat} (h : x ≤ y) : start x ≤ start y := by
  unfold start
  omega

theorem manRank_lt {r w : Nat} (r28 : r < 28) (w4 : 4 ≤ w) (w32 : w < 32)
    (distinct : r ≠ w) : manRank r w < 760 := by
  have m := start_mono (x := r+1) (y := 28) (by omega)
  have b := (manRank_bounds r28 w4 w32 distinct).2
  have v : start 28 = 760 := by decide +kernel
  omega

theorem manRank_inj {r w s v : Nat}
    (r28 : r < 28) (s28 : s < 28)
    (w4 : 4 ≤ w) (w32 : w < 32) (v4 : 4 ≤ v) (v32 : v < 32)
    (rw : r ≠ w) (sv : s ≠ v) (same : manRank r w = manRank s v) :
    r = s ∧ w = v := by
  have hr : r = s := by
    have a := manRank_bounds r28 w4 w32 rw
    have b := manRank_bounds s28 v4 v32 sv
    rcases Nat.lt_trichotomy r s with h|h|h
    · have m := start_mono (x := r+1) (y := s) (by omega)
      omega
    · exact h
    · have m := start_mono (x := s+1) (y := r) (by omega)
      omega
  subst s
  simp only [manRank,Nat.add_left_cancel_iff,whiteRank] at same
  split at same <;> split at same <;> omega

def address (r w a b c t : Nat) : Nat := 2*(4060*manRank r w+kingRank a b c)+t

theorem address_lt {r w a b c t : Nat}
    (r28 : r < 28) (w4 : 4 ≤ w) (w32 : w < 32) (rw : r ≠ w)
    (ab : a < b) (bc : b < c) (c30 : c < 30) (t2 : t < 2) :
    address r w a b c t < 6171200 := by
  have hm := manRank_lt r28 w4 w32 rw
  have hk := kingRank_lt ab bc c30
  unfold address
  omega

theorem address_inj {r w a b c t s v x y z u : Nat}
    (r28 : r < 28) (s28 : s < 28)
    (w4 : 4 ≤ w) (w32 : w < 32) (rw : r ≠ w)
    (v4 : 4 ≤ v) (v32 : v < 32) (sv : s ≠ v)
    (ab : a < b) (bc : b < c) (c30 : c < 30)
    (xy : x < y) (yz : y < z) (z30 : z < 30)
    (t2 : t < 2) (u2 : u < 2)
    (same : address r w a b c t = address s v x y z u) :
    r = s ∧ w = v ∧ a = x ∧ b = y ∧ c = z ∧ t = u := by
  have h1 := kingRank_lt ab bc c30
  have h2 := kingRank_lt xy yz z30
  unfold address at same
  have hm : manRank r w = manRank s v := by omega
  have hk : kingRank a b c = kingRank x y z := by omega
  obtain ⟨hr,hw⟩ := manRank_inj r28 s28 w4 w32 v4 v32 rw sv hm
  obtain ⟨ha,hb,hc⟩ := kingRank_inj ab bc xy yz hk
  exact ⟨hr,hw,ha,hb,hc,by omega⟩

def squeeze (r w k : Nat) : Nat :=
  k - (if r < k then 1 else 0) - (if w < k then 1 else 0)

theorem squeeze_lt {r w k j : Nat} (rw : r ≠ w)
    (kr : k ≠ r) (kw : k ≠ w) (jr : j ≠ r) (jw : j ≠ w) (kj : k < j) :
    squeeze r w k < squeeze r w j := by
  unfold squeeze
  split <;> split <;> split <;> split <;> omega

theorem squeeze_bound {r w k : Nat} (r28 : r < 28) (w32 : w < 32) (k32 : k < 32)
    (kw : k ≠ w) : squeeze r w k < 30 := by
  unfold squeeze
  split <;> split <;> omega

theorem squeeze_inj {r w k j : Nat} (rw : r ≠ w)
    (kr : k ≠ r) (kw : k ≠ w) (jr : j ≠ r) (jw : j ≠ w)
    (eq : squeeze r w k = squeeze r w j) : k = j := by
  rcases Nat.lt_trichotomy k j with h|h|h
  · have bound := squeeze_lt rw kr kw jr jw h
    omega
  · exact h
  · have bound := squeeze_lt rw jr jw kr kw h
    omega

structure Layout where
  red : Nat
  white : Nat
  k0 : Nat
  k1 : Nat
  k2 : Nat
  turn : Nat
  deriving DecidableEq

def Legal (l : Layout) : Prop :=
  l.red < 28 ∧ 4 ≤ l.white ∧ l.white < 32 ∧ l.red ≠ l.white ∧
  l.k0 < l.k1 ∧ l.k1 < l.k2 ∧ l.k2 < 32 ∧ l.turn < 2 ∧
  l.k0 ≠ l.red ∧ l.k0 ≠ l.white ∧
  l.k1 ≠ l.red ∧ l.k1 ≠ l.white ∧
  l.k2 ≠ l.red ∧ l.k2 ≠ l.white

def layoutAddress (l : Layout) : Nat :=
  address l.red l.white
    (squeeze l.red l.white l.k0) (squeeze l.red l.white l.k1) (squeeze l.red l.white l.k2) l.turn

theorem layout_address_lt (l : Layout) (ok : Legal l) :
    layoutAddress l < 6171200 := by
  obtain ⟨r28,w4,w32,rw,k01,k12,k32,t2,h0r,h0w,h1r,h1w,h2r,h2w⟩ := ok
  exact address_lt r28 w4 w32 rw
    (squeeze_lt rw h0r h0w h1r h1w k01)
    (squeeze_lt rw h1r h1w h2r h2w k12) (squeeze_bound r28 w32 k32 h2w) t2

theorem layout_address_inj {l m : Layout} (left : Legal l) (right : Legal m)
    (same : layoutAddress l = layoutAddress m) : l = m := by
  obtain ⟨r28,w4,w32,rw,k01,k12,k32,t2,h0r,h0w,h1r,h1w,h2r,h2w⟩ := left
  obtain ⟨s28,v4,v32,sv,k01',k12',k32',u2,h0s,h0v,h1s,h1v,h2s,h2v⟩ := right
  unfold layoutAddress at same
  obtain ⟨hr,hw,ha,hb,hc,ht⟩ := address_inj r28 s28 w4 w32 rw v4 v32 sv
    (squeeze_lt rw h0r h0w h1r h1w k01)
    (squeeze_lt rw h1r h1w h2r h2w k12) (squeeze_bound r28 w32 k32 h2w)
    (squeeze_lt sv h0s h0v h1s h1v k01')
    (squeeze_lt sv h1s h1v h2s h2v k12') (squeeze_bound s28 v32 k32' h2v) t2 u2 same
  have k0 : l.k0 = m.k0 :=
    squeeze_inj rw h0r h0w (by simpa [hr] using h0s) (by simpa [hw] using h0v)
      (by simpa [hr,hw] using ha)
  have k1 : l.k1 = m.k1 :=
    squeeze_inj rw h1r h1w (by simpa [hr] using h1s) (by simpa [hw] using h1v)
      (by simpa [hr,hw] using hb)
  have k2 : l.k2 = m.k2 :=
    squeeze_inj rw h2r h2w (by simpa [hr] using h2s) (by simpa [hw] using h2v)
      (by simpa [hr,hw] using hc)
  cases l
  cases m
  simp_all

#print axioms layout_address_inj
#print axioms layout_address_lt
#print axioms address_lt
#print axioms cache_formulas

end ClassicGames.Checkers.DenseRank
