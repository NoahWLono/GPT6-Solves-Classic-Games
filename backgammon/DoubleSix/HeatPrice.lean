import DoubleSix.ExpPost
import DoubleSix.CellGame

/-! Deep in the match the score only enters the opening game via
the payment for each signed number of points. D is a uniform bound
including backgammons. No hypothesis on the optimal policy is needed. -/
namespace DoubleSix.Heat
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Tilt DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary DoubleSix.Cell
open DoubleSix.Exponential (amount_le)
noncomputable section

def D (k : ℕ) := 2^k*3
def H (k : ℕ) (p : Prize) := openingValue (layer k false (fun _ _ => true) p)
def z (p : Bool) (j : ℕ) : ℝ := if p then -(j:ℝ) else j
def child (k n m : ℕ) : Prize := fun p j => if p then F k n (m-j) else F k (n-j) m

variable {k n m : ℕ} {p q : Prize}

theorem size (k : ℕ) : 1 < D k := by
  have : 0 < (2:ℕ)^k := by positivity
  unfold D
  omega

theorem cmp {u v : Units} {i l : ℝ} {a b : Bool → ℕ → Bool}
    (same : ∀ j s, s ≤ 2^k → a j s = b j s) (org : u.eval i ≤ v.eval l)
    (orders : ∀ j s, 0 < s → s ≤ D k → u.eval (p j s) ≤ v.eval (q j s)) :
    u.eval (openingValue (layer k false a p)) ≤ v.eval (openingValue (layer k false b q)) := by
  have rel : Twin (layer k false a p) (layer k false b q) Eq u v := by
    have pass (j) (c : Capped k) : u.eval (p j (amount c)) ≤ v.eval (q j (amount c)) :=
      orders j _ (stake_pos c) (by have := amount_le c; unfold D; omega)
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c _ rfl j s
        change u.eval (p j (Cube.stake (decode c) * Cube.factor s false (decode c))) ≤
          v.eval (q j (Cube.stake (decode c) * Cube.factor s false (decode c)))
        rw [award_points]
        exact orders _ _ (payout c s (amount_le c)).1 (payout c s (amount_le c)).2
      rintro c _ rfl yes
      refine Or.inr ⟨?_,pass false c,rfl⟩
      simpa only [quiet,layer,same _ _ (amount_le c)] using yes
    rintro c _ rfl yes
    refine ⟨?_,pass true c,rfl⟩
    simpa only [layer,same _ _ (amount_le c)] using yes
  exact rel.opening org rfl

theorem mono (o : ∀ j s, 0 < s → s ≤ D k → p j s ≤ q j s) : H k p ≤ H k q := by
  have l := cmp (u:=unit) (v:=unit) (a:=fun _ _ => true) (b:=fun _ _ => true)
    (p:=p) (q:=q) (k:=k) (fun _ _ _ => rfl) (le_refl (unit.eval 0))
    (fun j s h d => unit.mono (o j s h d))
  simpa only [identity] using l

theorem affine (k : ℕ) (p : Prize) (u : Units) :
    H k (fun j s => u.eval (p j s)) = u.eval (H k p) := by
  let all : Bool → ℕ → Bool := fun _ _ => true
  have l : ∀ j s, s ≤ 2^k → all j s = all j s := fun _ _ _ => rfl
  unfold H
  apply le_antisymm
  · rw [← identity (openingValue _)]
    exact cmp l (i:=u.eval 0) (l:=0) (identity _).le (fun _ _ _ _ => (identity _).le)
  rw [← identity (openingValue (layer k false _ (fun j s => u.eval (p j s))))]
  exact cmp l (i:=0) (l:=u.eval 0) (identity _).ge (fun _ _ _ _ => (identity _).ge)

theorem plus (k : ℕ) (p : Prize) (x : ℝ) :
    H k (fun j s => p j s + x) = H k p + x := by
  simpa only [shift_eval] using affine k p (shift x)

theorem near {x : ℝ} (o : ∀ j s, 0 < s → s ≤ D k → p j s ≤ q j s + x) :
    H k p ≤ H k q + x := by rw [← plus]; exact mono o

theorem exchange (a : ∀ j s, p j s = -q (!j) s) : H k p = -H k q :=
  Exchange.fresh_dual (Exchange.layers k false (fun _ _ => rfl) a)

theorem fair (k : ℕ) : H k z = 0 := Exchange.opening_fair k false

theorem dynamic (k : ℕ) (hn : D k < n) (hm : D k < m) :
    F k n m = H k (child k n m) := by
  have an := lt_trans (size _) hn
  have am := lt_trans (size _) hm
  let a := fun p s => decide (¬Cube.crawford (Contest.live n m) ∧ s < (Contest.live n m).away p)
  have same (j s) (h : s ≤ 2^k) : a j s = true := by
    apply decide_eq_true
    refine ⟨noCrawford an am,?_⟩
    unfold D at hn hm
    cases j <;> simp only [Contest.live,if_true,Bool.false_eq_true,if_false] <;> omega
  have e (j s) (hs : 0 < s) :
      probability.eval (prizes k n m j s) = unit.eval (child k n m j s) := by
    rw [identity]
    cases j
    · exact gains _ an am hs
    exact loses _ an am hs
  rw [← Contest.price k (by omega) (by omega)]
  unfold stage matchLayer H
  rw [← identity (openingValue (layer k false _ (child _ _ _)))]
  exact le_antisymm
    (cmp same (i:=0) (l:=probability.eval 0) (identity _).ge (fun j s h _ => (e j s h).le))
    (cmp (fun j s h => (same j s h).symm) (i:=probability.eval 0) (l:=0)
      (identity _).le (fun j s h _ => (e j s h).ge))

#print axioms dynamic
#print axioms affine
end
end DoubleSix.Heat
