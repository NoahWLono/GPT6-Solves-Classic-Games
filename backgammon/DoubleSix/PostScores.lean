import DoubleSix.PostKernel

/-! The six-reward recursion applies to every standard post-Crawford
opening with a positive exponent cap. One live offer and one take are
the only possible cube changes. -/
namespace DoubleSix.Boundary
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Series DoubleSix.Coordinate

variable {k n : ℕ}

theorem next (n j : ℕ) (used : Bool) :
    Cube.nextScore (score n used) false j = score (n-j) true := by
  have u := (Cube.stays_post (s:=score n used) (by
    cases used
    · exact Or.inr ⟨rfl,Or.inr rfl⟩
    · exact Or.inl rfl) false j).1
  simp only [Cube.nextScore] at u
  unfold Cube.nextScore
  rw [u]
  simp only [score]
  congr 1
  funext p
  cases p <;> rfl

theorem award (k n : ℕ) (used p : Bool) {j : ℕ} (h : 0 < j) :
    probability.eval (settle (fresh k) (score n used) p j) =
      if p then 0 else P k (n-j) := by
  rw [settle,if_neg (by omega)]
  cases p
  · simp only [Bool.false_eq_true,if_false]
    by_cases a : n ≤ j
    · rw [if_pos (show (score n used).away false ≤ j from a),P,if_pos (by omega)]
      norm_num [chance,sign]
    rw [if_neg (show ¬(score n used).away false ≤ j from a),next,P,if_neg (by omega)]
  · rw [if_pos (show (score n used).away true ≤ j from h)]
    norm_num [chance,sign]

def Link (p : 0 < k) (c : Capped 1) (d : Capped k) : Prop :=
  (c = none ∧ d = none) ∨ (c = paid ∧ d = Post.paid p)

theorem center {p : 0 < k} : Link p none none := Or.inl ⟨rfl,rfl⟩

theorem matched {pos : 0 < k} {c d} (r : Link pos c d) (n : ℕ) (p : Bool) (l : Side) :
    unit.eval ((terms (window (P k) n)).win p c l) =
    probability.eval ((system k n true).win p d l) := by
  have a : Cube.stake (decode d) * Cube.factor l false (decode d) = points c l := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · unfold points
      rw [Cube.ordinary,Cube.ordinary]
      rfl
  have q := (pts c l).1
  rw [identity]
  change _ = probability.eval (settle _ _ _ (Cube.stake (decode d) * Cube.factor l false (decode d)))
  rw [a,award _ _ _ _ q]
  rfl

theorem closed {pos : 0 < k} {c d} (r : Link pos c d) (n : ℕ) :
    (system k n true).canOffer true d = false := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [system,matchLayer,layer,decode,Post.paid,Cube.stake,Cube.center,score]

theorem live {pos : 0 < k} {c d} (r : Link pos c d) (h : 1 < n) :
    (terms (window (P k) n)).canOffer false c = (system k n true).canOffer false d := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [system,terms,paid,matchLayer,layer,eligible,Post.paid,decode,Cube.stake,Cube.center,
      Cube.crawford,score,pos,h]

theorem exchange {pos : 0 < k} {c d} (r : Link pos c d) (n : ℕ)
    (hc : (terms (window (P k) n)).canOffer false c = true) :
    unit.eval ((terms (window (P k) n)).pass false c) =
      probability.eval ((system k n true).pass false d) ∧
    Link pos ((terms (window (P k) n)).accepted false c)
      ((system k n true).accepted false d) := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · constructor
    · rw [identity]
      exact (award k n true false (Nat.one_pos)).symm
    · exact Or.inr ⟨rfl,Post.take pos⟩
  · simp [terms,paid,Post.paid] at hc

theorem compare (pos : 0 < k) (h : 1 < n) :
    Compare (terms (window (P k) n)) (system k n true) (Link pos) unit probability ∧
    Compare (system k n true) (terms (window (P k) n))
      (fun d c => Link pos c d) probability unit := by
  constructor
  · constructor
    · intro c d cd
      exact ⟨rfl,closed cd n⟩
    · intro c d cd p l
      exact (matched cd _ p l).le
    · intro c d cd opt
      obtain ⟨eq,ok⟩ := exchange cd _ opt
      exact Or.inr ⟨(live cd h).symm.trans opt,eq.le,ok⟩
  · constructor
    · intro d c cd
      exact ⟨closed cd n,rfl⟩
    · intro d c cd p l
      exact (matched cd _ p l).ge
    · intro d c cd opt
      have yes := (live cd h).trans opt
      obtain ⟨eq,ok⟩ := exchange cd _ yes
      exact Or.inr ⟨yes,eq.ge,ok⟩

theorem post_board (pos : 0 < k) (h : 1 < n) {c d} (cd : Link pos c d)
    (b : Position) (p : Bool) :
    value _ (game (terms (window (P k) n))) (b,p,c) =
    probability.eval (matchValue k (score n true) (b,p,d)) := by
  have z : unit.eval (1/2) = probability.eval 0 := by norm_num [chance]
  obtain ⟨a,g⟩ := compare pos h
  have e := le_antisymm (a.values z cd b p) (g.values z.symm cd b p)
  rw [identity] at e
  exact e

theorem recurrence (pos : 0 < k) (h : 1 < n) :
    P k n = H (window (P k) n) := by
  have z : unit.eval (1/2) = probability.eval 0 := by norm_num [chance]
  obtain ⟨a,g⟩ := compare pos h
  have e := le_antisymm (a.opening z center) (g.opening z.symm center)
  have top : openingValue (system k n true) = fresh k (score n true) :=
    congrFun (score_equation _) _
  rw [identity,top] at e
  rw [P,if_neg (by omega)]
  exact e.symm

theorem sequence (pos : 0 < k) : Sequence H (P k) := by
  refine ⟨law,by simp [P],?_⟩
  intro m hm
  by_cases e : m=1
  · subst m
    have w (j) (hj : Award j) : window (P k) 1 j = 1 := by
      rw [window,Nat.sub_eq_zero_of_le hj.1]
      simp [P]
    rw [first,← fair]
    exact le_antisymm (law.mono fun j hj => (w j hj).ge) (law.mono fun j hj => (w j hj).le)
  exact recurrence pos (by omega)

theorem independent {m : ℕ} (kpos : 0 < k) (mpos : 0 < m) : P k = P m := by
  have s := sequence kpos
  have t := sequence mpos
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i=0
    · rw [e,s.base,t.base]
    rw [s.step (Nat.pos_of_ne_zero e),t.step (Nat.pos_of_ne_zero e)]
    have q (j) (hj : Award j) : window (P k) i j = window (P m) i j :=
      ih (i-j) (by unfold Award at hj; omega)
    exact le_antisymm (s.mono fun j h => (q j h).le) (s.mono fun j h => (q j h).ge)

theorem full_rate :
    ∃ t : ℝ, Root H t ∧ 2 ≤ t^6 ∧ t ≤ 2 ∧
      ∀ k : ℕ, 0 < k → ∀ n, t^n * P k n ≤ 1 ∧ 1 ≤ t^(n+5) * P k n := by
  obtain ⟨t,ht,_⟩ := law.exists_root
  exact ⟨t,ht,(law.range ht).1,(law.range ht).2,fun _ h => (sequence h).geometric ht⟩

#print axioms post_board
#print axioms sequence
#print axioms independent
#print axioms full_rate
end DoubleSix.Boundary
