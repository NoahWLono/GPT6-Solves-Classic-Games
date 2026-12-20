import DoubleSix.MonotoneScore

/-! Win j, lose r times j. The minimizer can only offer below 2^h.
At the maximum reachable exponent h+1 the minimizer owns, since
only the maximizer could have made the final offer. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Boundary DoubleSix.Contest

variable {k l h n m : ℕ} {r : ℝ}

noncomputable def reward (r : ℝ) (p : Bool) (j : ℕ) : ℝ :=
  if p then -(r*j) else j

noncomputable def trial (l h : ℕ) (r : ℝ) :=
  layer l false (fun p s => decide (p = false ∨ s < 2^h)) (reward r)

noncomputable def W (h : ℕ) (r : ℝ) : ℝ :=
  openingValue (trial (h+1) h r)

abbrev amount (c : Capped k) := Cube.stake (decode c)

def owns (p : Bool) (c : Capped k) :=
  (decode c).owner = none ∨ (decode c).owner = some p

theorem offer (l h : ℕ) (r : ℝ) (p : Bool) (c : Capped l) :
    (trial l h r).canOffer p c = true ↔
      (decode c).exponent < l ∧ owns p c ∧ (p=false ∨ amount c < 2^h) := by
  simp [trial,layer,eligible,owns,amount,and_assoc]

theorem match_live (k : ℕ) (hn : 1<n) (hm : 1<m) (p : Bool) (c : Capped k) :
    (stage k n m).canOffer p c = true ↔
      (decode c).exponent < k ∧ owns p c ∧ amount c < (if p then m else n) := by
  simp [stage,matchLayer,layer,eligible,owns,amount,noCrawford hn hm,Contest.live,and_assoc]
  exact fun _ _ _ => noCrawford hn hm

theorem taken {p : Bool} {c : Capped k} {d : Capped l}
    (hc : (decode c).exponent < k) (hd : (decode d).exponent < l) (eq : decode c=decode d) :
    decode (accept p c) = decode (accept p d) := by
  rw [accept_spec _ _ hc,accept_spec _ _ hd,eq]

theorem price_lt {i j : ℕ} (p : i < j) : (2:ℕ)^i < 2^j :=
  Nat.pow_lt_pow_right (by decide) p

theorem price_le {i j : ℕ} (p : i ≤ j) : (2:ℕ)^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) p

theorem from_price {c : Capped k} (e : amount c < 2^h) : (decode c).exponent < h :=
  lt_of_not_ge fun a => not_lt_of_ge (price_le a) e

theorem tick {c : Capped k} {p : Bool} (a : (decode c).exponent < k) :
    amount (accept p c) = 2*amount c ∧ (decode (accept p c)).owner = some (!p) := by
  unfold amount
  rw [accept_spec _ _ a]
  exact (Cube.take_valid _ _).2

theorem bound (d : Capped k) : (decode d).exponent ≤ k := by
  rcases d with _|⟨i,p⟩
  · exact Nat.zero_le _
  exact i.isLt

theorem payout (c : Capped k) (l : Side) (a : amount c ≤ n) :
    0 < amount c * Cube.factor l false Cube.center ∧
    amount c * Cube.factor l false Cube.center ≤ n*3 :=
  ⟨Nat.mul_pos (stake_pos c) (terminal l).1, Nat.mul_le_mul a (terminal l).2⟩

noncomputable def shift (D : ℝ) : Units := ⟨1,D,zero_le_one⟩
noncomputable def timesP (M : ℝ) (p : 0 ≤ M) : Units :=
  ⟨M/2,M/2,div_nonneg p (by norm_num)⟩

@[simp] theorem shift_eval (D z : ℝ) : (shift D).eval z = z+D := by
  simp [shift,Units.eval]

theorem times_eval {M : ℝ} (p : 0 ≤ M) (z : ℝ) :
    (timesP M p).eval z = M * probability.eval z := by
  rw [chance]
  unfold timesP Units.eval
  ring

#print axioms match_live
end DoubleSix.Tilt
