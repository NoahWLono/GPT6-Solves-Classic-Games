import WireCoverage

namespace ClassicGames.Checkers.Wire

/-- A canonical layout with n occupied squares appends exactly n base-128
digits. The bound does not depend on the number of empty squares. -/
theorem fold_radix_bounds (b : Board) (qs : List Square) (p : Nat) :
    128^(occupiedIn b qs)*p ≤ qs.foldl (extend b) p ∧
    qs.foldl (extend b) p < 128^(occupiedIn b qs)*(p+1) := by
  induction qs generalizing p with
  | nil => simp [occupiedIn]
  | cons q qs ih =>
    cases hc : codeOf (b.get q) with
    | none => simpa [occupiedIn,extend,hc] using ih p
    | some c =>
      have cnt : occupiedIn b (q::qs) = occupiedIn b qs + 1 := by
        simp [occupiedIn,hc]
      have d := (codeFacts hc).1
      have sq := q.isLt
      let n := occupiedIn b qs
      let t := 128*p+4*q.val+c
      have h := ih t
      have lo : 128*p ≤ t := by dsimp [t]; omega
      have hi : t+1 ≤ 128*(p+1) := by dsimp [t]; omega
      rw [cnt]
      simp only [List.foldl_cons,extend,hc]
      change 128^(n+1)*p ≤ qs.foldl (extend b) t ∧
        qs.foldl (extend b) t < 128^(n+1)*(p+1)
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ lo) h.1,
        Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left _ hi)⟩

theorem encode_radix_bounds (p : Position) :
    2*128^(occupiedIn p.board sqs) ≤ encode p ∧
    encode p < 4*128^(occupiedIn p.board sqs) := by
  have h := fold_radix_bounds p.board sqs 1
  have eq : encode p = 2*(sqs.foldl (extend p.board) 1)+
      (if p.turn == .white then 1 else 0) := rfl
  rw [eq]
  split <;> simp at * <;> omega

theorem five_below_six_boundary (p : Position) (h : occupiedIn p.board sqs ≤ 5) :
    encode p < 2^43 := by
  have br := (encode_radix_bounds p).2
  have hp : 128^(occupiedIn p.board sqs) ≤ 128^5 := Nat.pow_le_pow_right (by decide) h
  have value : 4*128^5 < (2:Nat)^43 := by decide +kernel
  omega

theorem six_above_boundary (p : Position) (h : occupiedIn p.board sqs = 6) :
    2^43 ≤ encode p := by
  have br := (encode_radix_bounds p).1
  rw [h] at br
  exact br

#print axioms five_below_six_boundary
#print axioms six_above_boundary
end ClassicGames.Checkers.Wire
