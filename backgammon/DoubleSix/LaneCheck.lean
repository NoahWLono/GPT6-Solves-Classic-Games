import DoubleSix.LaneMax

/-! A range check on all digits without a scalar loop. -/
namespace DoubleSix.Lanes
variable {b n a X : ℕ} {f : ℕ → ℕ}

def broadcast (b n a : ℕ) :=
  a * (((1 <<< ((b+1)*n)) - 1) / ((1 <<< (b+1))-1))

theorem geometric (b n : ℕ) :
    (2^(b+1)-1) * pack (b+1) n (fun _ => 1) + 1 = 2^((b+1)*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.mul_succ,pow_add 2 ((b+1)*n),← ih]
    have h : 2^(b+1)-1 + 1 = 2^(b+1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
    generalize 2^(b+1)-1 = u at *
    rw [← h]
    ring

theorem broadcast_eq (b n a : ℕ) : broadcast b n a = splat b n a := by
  unfold broadcast splat
  simp only [Nat.shiftLeft_eq,one_mul]
  have pos : 0 < 2^(b+1)-1 := by
    rw [pow_succ]
    have : 0 < 2^b := by positivity
    omega
  rw [← geometric,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos,scale]
  simp

theorem digits (b n a : ℕ) : broadcast b n a = pack (b+1) n (fun _ => a) :=
  broadcast_eq _ _ _

def high (b n : ℕ) := vmax b (broadcast b n (2^b)) (broadcast b n (2^b-1))

theorem high_eq {g : ℕ → ℕ} (hf : Small b n f) (hg : Small b n g) :
    high b n (pack (b+1) n f) (pack (b+1) n g) =
      pack (b+1) n (fun i => max (f i) (g i)) := by
  simp only [high,broadcast_eq,parallel hf hg]

theorem Small.next (s : Small b n f) : Small (b+1) n f := by
  intro i hi
  have := s i hi
  rw [pow_succ]; omega

def Fits (b n a X : ℕ) :=
  X < 1 <<< ((b+1)*n) ∧ X &&& broadcast b n (2^b-1) = X ∧
    high b n X (broadcast b n a) = broadcast b n a

instance (b n a X : ℕ) : Decidable (Fits b n a X) := by unfold Fits; infer_instance

theorem decode (h : Fits b n a X) (ha : a < 2^b) :
    pack (b+1) n (get (b+1) X) = X ∧ ∀ i < n, get (b+1) X i ≤ a := by
  have size : X < 2^((b+1)*n) := by simpa only [Nat.shiftLeft_eq,one_mul] using h.1
  have store := from_get size
  refine ⟨store,?_⟩
  have mask : Small (b+1) n (fun _ => 2^b-1) := by
    apply Small.next
    intro _ _
    have : 0 < 2^b := by positivity
    simp only; omega
  have full := small_get (b+1) n X
  have sm : Small b n (get (b+1) X) := by
    have low := band full mask
    rw [store,← digits,h.2.1] at low
    have f : Small (b+1) n (fun i => get (b+1) X i &&& (2^b-1)) :=
      fun i hi => lt_of_le_of_lt Nat.and_le_left (full i hi)
    intro i hi
    have e := unpack f hi
    rw [← low,Nat.and_two_pow_sub_one_eq_mod] at e
    exact e.le.trans_lt (Nat.mod_lt _ (by positivity))
  have c : Small b n (fun _ => a) := fun _ _ => ha
  have eq := high_eq sm c
  rw [store,← digits,h.2.2] at eq
  have t : Small b n (fun i => max (get (b+1) X i) a) :=
    fun i hi => max_lt (sm _ hi) ha
  intro i hi
  have e := unpack t.next hi
  rw [← eq,digits,unpack c.next hi] at e
  exact (le_max_left _ _).trans e.ge

#print axioms decode
end DoubleSix.Lanes
