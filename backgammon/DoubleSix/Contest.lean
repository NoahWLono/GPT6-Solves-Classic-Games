import DoubleSix.PostScores
import DoubleSix.Duplex
import DoubleSix.LowerScore

/-! Score coordinates for the actual standard game. The first coordinate
is the distance of player zero. Both coordinates count points to go.
At a boundary one game of Crawford is followed by post-Crawford play. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

def live (n m : ℕ) : Cube.Score := ⟨fun p => if p then m else n,false⟩

noncomputable def F (k n m : ℕ) : ℝ :=
  if n = 0 then 1 else if m = 0 then 0 else probability.eval (fresh k (live n m))

noncomputable def prizes (k n m : ℕ) : Bool → ℕ → ℝ :=
  settle (fresh k) (live n m)

noncomputable def stage (k n m : ℕ) :=
  matchLayer k (live n m) (prizes k n m)

variable {k n m j : ℕ}

theorem price (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    probability.eval (openingValue (stage k n m)) = F k n m := by
  have e : openingValue (stage k n m) = fresh k (live n m) :=
    congrFun (score_equation k) _
  rw [F,if_neg (by omega),if_neg (by omega),e]

theorem flip (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    F k n m + F k m n = 1 := by
  have sw : Exchange.swap (live n m) = live m n := by
    unfold Exchange.swap live
    congr 1
    funext p
    cases p <;> rfl
  simp only [F,ne_of_gt hn,ne_of_gt hm,if_false,chance]
  rw [Exchange.score_exchange k (live n m),sw]
  ring

theorem noCrawford (hn : 1 < n) (hm : 1 < m) : ¬Cube.crawford (live n m) := by
  simp [Cube.crawford,live]
  omega

theorem ready (hk : 0 < k) (hn : 1 < n) (hm : 1 < m) :
    (stage k n m).canOffer false none = true := by
  simp [stage,matchLayer,layer,eligible,decode,Cube.center,Cube.stake,hk,noCrawford hn hm]
  exact hn

theorem transfer (hn : 1 < n) (hm : 1 < m) (p : Bool) (j : ℕ) :
    Cube.nextScore (live n m) p j =
      if p then live n (m-j) else live (n-j) m := by
  simp only [Cube.nextScore,noCrawford hn hm,decide_false]
  cases p <;> simp only [live,if_true,Bool.false_eq_true,if_false,Bool.or_false] <;>
    congr 1 <;> funext q <;> cases q <;> rfl

theorem gains (k : ℕ) (hn : 1 < n) (hm : 1 < m) (hj : 0 < j) :
    probability.eval (prizes k n m false j) = F k (n-j) m := by
  rw [prizes,settle,if_neg (by omega)]
  by_cases h : n ≤ j
  · rw [if_pos (show (live n m).away false ≤ j from h),F,if_pos (by omega)]
    norm_num [chance,sign]
  rw [if_neg (show ¬(live n m).away false ≤ j from h),transfer hn hm,F,
    if_neg (show n-j ≠ 0 by omega),if_neg (show m ≠ 0 by omega)]
  rfl

theorem loses (k : ℕ) (hn : 1 < n) (hm : 1 < m) (hj : 0 < j) :
    probability.eval (prizes k n m true j) = F k n (m-j) := by
  rw [prizes,settle,if_neg (by omega),F,if_neg (show n ≠ 0 by omega)]
  by_cases h : m ≤ j
  · rw [if_pos (show (live n m).away true ≤ j from h),if_pos (by omega)]
    norm_num [chance,sign]
  rw [if_neg (show ¬(live n m).away true ≤ j from h),transfer hn hm,
    if_neg (show m-j ≠ 0 by omega)]
  rfl

theorem disabled (k n : ℕ) (p : Bool) :
    (stage k n 1).canOffer p none = false := by
  have h : Cube.crawford (live n 1) := ⟨rfl,Or.inr rfl⟩
  simp [stage,matchLayer,layer,h]

theorem crawford_le (hk : 0 < k) (hn : 0 < n) : F k n 1 ≤ P k n := by
  let R := fun (c : Capped k) (d : Capped 1) => c = none ∧ d = none
  have h : Duplex (stage k n 1) (terms (window (P k) n))
      (fun u c d => u = probability ∧ R c d) unit := by
    constructor
    · intro u
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,rfl,rfl⟩ p l
        change probability.eval (settle _ (score n false) p (points none l)) ≤ _
        rw [identity,award _ _ _ _ (pts none l).1]
        exact le_rfl
      · rintro c d ⟨_,rfl,_⟩ opt
        change (stage k n 1).canOffer false none = true at opt
        rw [disabled] at opt
        contradiction
    · intro u c d _ a
      exact False.elim (Bool.false_ne_true a)
  have z : probability.eval 0 ≤ unit.eval (1/2) := by norm_num [chance]
  have bound := h.opening (u:=probability) (i:=0) (j:=1/2)
    (by rintro w c d ⟨rfl,_⟩; exact z) ⟨rfl,rfl,rfl⟩
  rw [price k hn Nat.one_pos,identity] at bound
  rw [(sequence hk).step hn]
  exact bound

theorem crawford_prev (hk : 0 < k) (hn : 0 < n) : P k (n-1) * (1/2) ≤ F k n 1 := by
  let v := fun _ : ℕ => P k (n-1)
  have h : Duplex (terms v) (stage k n 1)
      (fun u _ d => u=unit ∧ d=none) probability := by
    constructor
    · intro u
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,rfl⟩ p l
        change unit.eval ((terms v).win p c l) ≤
          probability.eval (settle _ (score n false) p (points none l))
        rw [identity,award _ _ _ _ (pts none l).1]
        cases p
        · exact (sequence hk).decreases (Nat.sub_le_sub_left (pts none l).1 n)
        · exact le_rfl
      · intro c d cd _
        exact Or.inl cd
    · rintro u c d ⟨_,rfl⟩ a
      rw [disabled] at a
      contradiction
  have bound := h.opening (u:=unit) (i:=0) (j:=0)
    (by rintro w c d ⟨rfl,_⟩; norm_num [chance]) ⟨rfl,rfl⟩
  rw [price k hn Nat.one_pos,identity] at bound
  rw [← law.constant ((sequence hk).positive (n-1)).le]
  exact bound

theorem crawford_ge (hk : 0 < k) (hn : 0 < n) : P k n * (1/2) ≤ F k n 1 :=
  (mul_le_mul_of_nonneg_right ((sequence hk).decreases (Nat.sub_le n 1))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (crawford_prev hk hn)

theorem edge (hk : 0 < k) (hm : 0 < m) :
    1/2 ≤ F k 1 m ∧ F k 1 m ≤ 1 := by
  have h := flip k Nat.one_pos hm
  have u := (crawford_le hk hm).trans ((sequence hk).decreases (show 1 ≤ m from hm))
  rw [Boundary.first] at u
  have q := crawford_ge hk hm
  have p := (sequence hk).positive m
  constructor <;> linarith

#print axioms crawford_le
#print axioms crawford_ge
#print axioms edge
end DoubleSix.Contest
