import DoubleSix.TiltBridge
import DoubleSix.AddMatch

/-! A game with exponential prices. Win j for A^j, lose j for L^j,
including every passed offer. Both values are in the first player's
signs. The two personal limits are exponents of the current cube. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Transport DoubleSix.Boundary
noncomputable section

def prize (A L : ℝ) (p : Bool) (j : ℕ) : ℝ := if p then L^j else A^j
def menu (k u v : ℕ) (A L : ℝ) :=
  layer k false (fun p s => decide (s < 2^(if p then v else u))) (prize A L)
def book (h : ℕ) (A L : ℝ) := menu (h+2) (h+1) h A L
def extended (h : ℕ) (A L : ℝ) := menu (h+2) (h+1) (h+2) A L
def J (h : ℕ) (A L : ℝ) := openingValue (book h A L)

def frozen : Terms Unit where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win p _ _ := if p then 0 else 1

def chanceA (b : Position) := value _ (game frozen) (b,true,())

variable {k h u v : ℕ} {A L : ℝ}

theorem allowed (k u v : ℕ) (A L : ℝ) (p : Bool) (c : Capped k) :
    (menu k u v A L).canOffer p c = true ↔
      (decode c).exponent < k ∧ owns p c ∧ amount c < 2^(if p then v else u) := by
  simp [menu,layer,eligible,owns,amount,and_assoc]

theorem paid (k u v : ℕ) (A L : ℝ) (p : Bool) (c : Capped k) (s : Side) :
    (menu k u v A L).win p c s = prize A L p (amount c * Cube.factor s false Cube.center) := by
  change prize A L p (Cube.stake (decode c)*Cube.factor s false (decode c)) = _
  rw [award_points]

theorem quietPair {X Y : Type} [Fintype X] [Fintype Y] {r : Terms X} {t : Terms Y}
    {c : X} {d : Y} {x y : Units} {i j : ℝ}
    (org : x.eval i ≤ y.eval j)
    (noA : r.canOffer false c = false) (noB : t.canOffer true d = false)
    (w : ∀ p s, x.eval (r.win p c s) ≤ y.eval (t.win p d s))
    (b : Position) (p : Bool) :
    x.eval (value _ (game r) (b,p,c)) ≤ y.eval (value _ (game t) (b,p,d)) ∧
    x.eval (roll r (value _ (game r)) b p c) ≤ y.eval (roll t (value _ (game t)) b p d) := by
  have cmp : Twin r t (fun e f => e=c ∧ f=d) x y := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro _ _ ⟨rfl,rfl⟩
        exact w
      rintro _ _ ⟨rfl,_⟩ off
      exact False.elim (Bool.false_ne_true (noA.symm.trans off))
    rintro _ _ ⟨_,rfl⟩ off
    exact False.elim (Bool.false_ne_true (noB.symm.trans off))
  exact ⟨cmp.values org ⟨rfl,rfl⟩ b p,cmp.1.rolls (cmp.values org) ⟨rfl,rfl⟩ b p⟩

structure Big (A : ℝ) (h : ℕ) : Prop where
  live : 0 < h
  up : 1 ≤ A
  large : 2 ≤ A^(2^h:ℕ)
  guarantee : ∀ b, 0 < chanceA b → 2 ≤ A^(2^h:ℕ) * chanceA b

theorem Big.mono (a : Big A h) {B : ℝ} (up : A ≤ B) : Big B h := by
  have bound := pow_le_pow_left₀ (zero_le_one.trans a.up) up (2^h:ℕ)
  exact ⟨a.live,a.up.trans up,a.large.trans bound,
    fun b pos => (a.guarantee b pos).trans (mul_le_mul_of_nonneg_right bound pos.le)⟩

theorem enough (one : 1 < A) : ∃ h, Big A h := by
  let f (b : Position) : ℝ := if 0 < chanceA b then 2/chanceA b else 2
  have h : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  obtain ⟨M,cap⟩ := h
  obtain ⟨j,tall⟩ := pow_unbounded_of_one_lt (max 2 M) one
  have huge := tall.le.trans (pow_le_pow_right₀ one.le
    (show j ≤ 2^(j+1) by exact (Nat.le_succ _).trans Nat.lt_two_pow_self.le))
  refine ⟨j+1,Nat.succ_pos _,one.le,(le_max_left _ _).trans huge,?_⟩
  intro b p
  have val : f b ≤ M := cap (Set.mem_range_self b)
  rw [show f b=2/chanceA b by simp [f,p]] at val
  exact (div_le_iff₀ p).mp (val.trans ((le_max_right _ _).trans huge))

#print axioms enough
end
end DoubleSix.Exponential
