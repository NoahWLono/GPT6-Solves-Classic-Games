import DoubleSix.Exchange

/-! Point values after exchanging the player names. Apply this both to
finite money games and to the entire finite-match recursion. -/
namespace DoubleSix.Exchange
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena

variable {k : ℕ}

def flip : Capped k → Capped k
| none => none
| some (j,p) => some (j,!p)

@[simp] theorem flip_none : flip (none : Capped k) = none := rfl

@[simp] theorem flip_twice (c : Capped k) : flip (flip c) = c := by
  rcases c with _|⟨i,p⟩ <;> simp [flip]

theorem exponent (c : Capped k) : (decode (flip c)).exponent = (decode c).exponent := by
  rcases c with _|⟨i,p⟩ <;> rfl

theorem eligible_flip (p : Bool) (c : Capped k) : eligible p c = eligible (!p) (flip c) := by
  rcases c with _|⟨i,q⟩
  · simp [eligible,decode,Cube.center]
  cases p <;> cases q <;> simp [eligible,flip,decode]

theorem factor_flip (c : Capped k) (j : Bool) (l : Side) :
    Cube.factor l j (decode (flip c)) = Cube.factor l j (decode c) := by
  rcases c with _|⟨i,q⟩ <;> simp [Cube.factor,decode,flip]

theorem accept_flip (p : Bool) (c : Capped k) : flip (accept p c) = accept (!p) (flip c) := by
  unfold accept
  simp only [exponent]
  split <;> rfl

theorem layers (k : ℕ) (j : Bool) {l m : Bool → ℕ → Bool} {a b : Bool → ℕ → ℝ}
    (live : ∀ p z, l p z = m (!p) z) (award : ∀ p z, a p z = -b (!p) z) :
    Dual (layer k j l a) (layer k j m b) flip := by
  constructor
  · intro p c
    simp only [layer,eligible_flip p,live p,Cube.stake,exponent]
  · exact accept_flip
  · intro p c
    simp only [layer,award,Cube.stake,exponent]
  · intro p c y
    simp only [layer,award,Cube.stake,exponent,factor_flip]

theorem money_dual (k : ℕ) (j : Bool) :
    Dual (money k j) (money k j) flip :=
  layers k j (fun _ _ => rfl) (fun p n => by cases p <;> simp)

theorem money_exchange (k : ℕ) (j : Bool) :
    value _ (game (money k j)) = reflect flip (value _ (game (money k j))) :=
  value_dual (money_dual k j)

set_option maxHeartbeats 600000 in
theorem opening_swap : (Cube.opening.map Prod.swap).Perm Cube.opening := by decide +kernel

theorem distinct : ∀ r ∈ Cube.opening, r.1 ≠ r.2 := by decide +kernel

theorem fresh_dual {r t : Terms (Capped k)} (h : Dual r t flip) :
    openingValue r = -openingValue t := by
  have e (d : Roll) (hd : d ∈ Cube.opening) : first r d = -first t d.swap := by
    have ne := distinct d hd
    have c : decide (d.swap.1 < d.swap.2) = !decide (d.1 < d.2) := by
      change decide (d.2 < d.1) = !decide (d.1 < d.2)
      by_cases lt : d.1 < d.2
      · simp [lt,not_lt.mpr lt.le]
      · simp [lt,show d.2 < d.1 by omega]
    unfold first
    rw [value_dual h,c]
    exact optimal_roll h _ _ _ _ _ _ (swap_roll initial.val d.1 d.2)
  have same := (opening_swap.map (first t)).sum_eq
  rw [List.map_map] at same
  unfold openingValue
  rw [sum_neg _ _ (first t ∘ Prod.swap) e,same,neg_div]

theorem opening_fair (k : ℕ) (j : Bool) : openingValue (money k j) = 0 := by
  have e := fresh_dual (money_dual k j)
  linarith

def swap (s : Cube.Score) : Cube.Score := ⟨fun t => s.away (!t),s.used⟩

theorem switch (s : Cube.Score) (p : Bool) (x : ℕ) :
    swap (Cube.nextScore s p x) = Cube.nextScore (swap s) (!p) x := by
  have cf : Cube.crawford (swap s) ↔ Cube.crawford s := by
    simp [Cube.crawford,swap,or_comm]
  unfold Cube.nextScore
  simp only [cf]
  unfold swap
  simp only
  congr 1
  funext q
  cases p <;> cases q <;> simp

theorem match_dual (k : ℕ) (s : Cube.Score) (f : Cube.Score → ℝ) :
    Dual (matchLayer k s (settle (fun z => -f (swap z)) s))
      (matchLayer k (swap s) (settle f (swap s))) flip := by
  apply layers
  · intro p z
    simp [Cube.crawford,swap,or_comm]
  · intro p z
    have a : (swap s).away (!p) = s.away p := by simp [swap]
    simp only [settle,a,switch]
    split_ifs <;> cases p <;> simp [sign]

theorem score_exchange (k : ℕ) (s : Cube.Score) : fresh k s = -fresh k (swap s) := by
  let f (z : Cube.Score) := -fresh k (swap z)
  have eq : openingOp k f = f := by
    funext t
    have e := fresh_dual (match_dual k t (fresh k))
    exact e.trans (congrArg Neg.neg (congrFun (score_equation k) (swap t)))
  exact congrFun (score_unique _ eq).symm s

theorem match_exchange (k : ℕ) (s : Cube.Score) :
    matchValue k s = reflect flip (matchValue k (swap s)) := by
  have h := match_dual k s (fresh k)
  have e : (fun z => -fresh k (swap z)) = fresh k :=
    funext fun z => (score_exchange k z).symm
  rw [e] at h
  exact value_dual h

theorem match_fair (k n : ℕ) (used : Bool) : fresh k ⟨fun _ => n,used⟩ = 0 := by
  have e : fresh k ⟨fun _ => n,used⟩ = -fresh k ⟨fun _ => n,used⟩ :=
    score_exchange k ⟨fun _ => n,used⟩
  linarith

theorem fair (L : ℕ) : startValue L = 0 := match_fair L L false

theorem exact_half (L : ℕ) : (1 + startValue L) / 2 = 1/2 := by rw [fair]; norm_num

#print axioms money_exchange
#print axioms opening_fair
#print axioms match_exchange
#print axioms exact_half
end DoubleSix.Exchange
