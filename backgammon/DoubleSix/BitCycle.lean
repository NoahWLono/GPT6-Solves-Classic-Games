import Std

/-! A two-mask antichain test for order-preserving scalar recurrences
with delays 1, 2, 3, 4 and 6. The finite search runs in the kernel. -/
namespace DoubleSix.BitCycle

def delays := [1,2,3,4,6]

def apart (h d m : Nat) : Bool :=
  let x := h &&& m
  let y := (h >>> d) &&& m
  x &&& y != x && x &&& y != y

def pass (n h : Nat) := delays.all fun d =>
  (decide (n < 6+d) || apart h d 63) && (decide (n < 8+d) || apart h d 189)

def reject (n h : Nat) : Nat → Bool
| 0 => !pass n h
| k+1 => !pass n h ||
  (reject (n+1) (2*h) k && reject (n+1) (2*h+1) k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem finite : reject 0 0 16 = true := by decide +kernel

def history (w : Nat → Bool) : Nat → Nat
| 0 => 0
| n+1 => 2 * history w n + (w n).toNat

theorem bit (w : Nat → Bool) (n j : Nat) (h : j < n) :
    (history w n).testBit j = w (n-1-j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [history]
    cases j with
    | zero =>
      simp only [Nat.add_sub_cancel,Nat.sub_zero]
      cases e : w n <;> simp [Nat.testBit_to_div_mod] <;> omega
    | succ j =>
      rw [Nat.testBit_succ,show (2 * history w n + (w n).toNat) / 2 = history w n by
        cases w n <;> simp <;> omega]
      rw [ih j (by omega)]
      congr 1
      omega

theorem conflict (w : Nat → Bool) : ∃ n, n ≤ 16 ∧ pass n (history w n) = false := by
  suffices step : ∀ k n, reject n (history w n) k = true →
      ∃ i, i ≤ n+k ∧ pass i (history w i) = false from step 16 0 finite
  intro k
  induction k with
  | zero =>
    intro n h
    exact ⟨n,Nat.le_refl n,by simpa [reject] using h⟩
  | succ k ih =>
    intro n h
    by_cases p : pass n (history w n) = false
    · exact ⟨n,by omega,p⟩
    have ok : pass n (history w n) = true := by cases e : pass n (history w n) <;> simp_all
    simp only [reject,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    have h' : reject (n+1) (history w (n+1)) k = true := by
      rw [history]
      cases w n
      · exact h.1
      · exact h.2
    obtain ⟨i,b,a⟩ := ih (n+1) h'
    exact ⟨i,by omega,a⟩

def Sep (w : Nat → Bool) (i j m : Nat) : Prop :=
  ∃ k, k ≤ i ∧ k ≤ j ∧ m.testBit k = true ∧ w (i-k) = true ∧ w (j-k) = false

def Both (w : Nat → Bool) (i j m : Nat) : Prop :=
  Sep w i j m ∧ Sep w j i m

theorem distinct_bits {w : Nat → Bool} {n d m : Nat} (h : d < n)
    (ok : Both w (n-1-d) (n-1) m) : apart (history w n) d m = true := by
  unfold apart
  simp only [Bool.and_eq_true,bne_iff_ne]
  obtain ⟨⟨a,ha,_,ma,xa,ya⟩,⟨b,_,hb,mb,yb,xb⟩⟩ := ok
  have e (i) (g : i ≤ n-1-d) :
      (history w n >>> d).testBit i = w (n-1-d-i) := by
    rw [Nat.testBit_shiftRight,bit _ _ _ (by omega)]
    congr 1
    omega
  constructor
  · intro c
    have b' := congrArg (fun z => Nat.testBit z b) c
    simp only [Nat.testBit_and,e _ hb,bit w n b (by omega),mb,yb,xb] at b'
    contradiction
  · intro c
    have a' := congrArg (fun z => Nat.testBit z a) c
    simp only [Nat.testBit_and,e _ ha,bit w n a (by omega),ma,ya,xa] at a'
    contradiction

theorem two_masks {w : Nat → Bool}
    (short : ∀ d ∈ delays, ∀ n, Both w (n+5) (n+5+d) 63)
    (long : ∀ d ∈ delays, ∀ n, Both w (n+7) (n+7+d) 189) : False := by
  obtain ⟨n,_,bad⟩ := conflict w
  suffices good : pass n (history w n) = true by rw [bad] at good; contradiction
  apply List.all_eq_true.mpr
  intro d hd
  rw [Bool.and_eq_true]
  constructor
  · by_cases h : n < 6+d
    · simp [h]
    rw [Bool.or_eq_true]
    right
    apply distinct_bits (by omega)
    rw [show n-1 = n-6-d+5+d by omega,show n-6-d+5+d-d = n-6-d+5 by omega]; exact short d hd _
  · by_cases h : n < 8+d
    · simp [h]
    rw [Bool.or_eq_true]
    right
    apply distinct_bits (by omega)
    rw [show n-1 = n-8-d+7+d by omega,show n-8-d+7+d-d = n-8-d+7 by omega]; exact long d hd _

#print axioms two_masks
end DoubleSix.BitCycle
