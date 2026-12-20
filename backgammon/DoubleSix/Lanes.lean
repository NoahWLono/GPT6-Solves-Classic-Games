import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Natural numbers as finite vectors. All scalar operations here are
kernel-reducible. The packer is linear even without bounds on digits.
Only decoding and Boolean intersection require non-overlap. -/
namespace DoubleSix.Lanes

def pack (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^b * pack b n (fun i => f (i+1))

def get (b x i : ℕ) := (x >>> (b*i)) % (2^b)

def Small (b n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^b

variable {b n i x : ℕ} {f g : ℕ → ℕ}

theorem Small.tail (h : Small b (n+1) f) : Small b n (fun i => f (i+1)) :=
  fun _ hi => h _ (Nat.succ_lt_succ hi)

theorem agree (h : ∀ i < n, f i = g i) : pack b n f = pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (g:=fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem zero (b n : ℕ) : pack b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,ih]

theorem add (b n : ℕ) (f g : ℕ → ℕ) :
    pack b n f + pack b n g = pack b n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem scale (b n a : ℕ) (f : ℕ → ℕ) :
    a * pack b n f = pack b n (fun i => a * f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,← ih (fun i => f (i+1))]
    ring

theorem sub (b : ℕ) (h : ∀ i < n, g i ≤ f i) :
    pack b n f - pack b n g = pack b n (fun i => f i - g i) := by
  have eq : pack b n (fun i => f i - g i) + pack b n g = pack b n f := by
    rw [add]
    exact agree fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem unpack (h : Small b n f) (hi : i < n) : get b (pack b n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have l := h 0 (by omega)
    cases i with
    | zero => simp [get,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
    | succ i =>
      unfold get
      rw [pack,Nat.shiftRight_eq_div_pow,Nat.mul_succ,add_comm (b*i),pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,zero_add,
        ← Nat.shiftRight_eq_div_pow]
      exact ih h.tail (by omega)

theorem small_get (b n x : ℕ) : Small b n (get b x) :=
  fun _ _ => Nat.mod_lt _ (by positivity)

theorem from_get (h : x < 2^(b*n)) : pack b n (get b x) = x := by
  induction n generalizing x with
  | zero =>
    simp at h
    simp [pack,h]
  | succ n ih =>
    have shift : (fun i => get b x (i+1)) = get b (x/2^b) := by
      funext i
      simp only [get,Nat.shiftRight_eq_div_pow,Nat.mul_succ,add_comm (b*i),pow_add,
        Nat.div_div_eq_div_mul]
    have l : x / 2^b < 2^(b*n) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [Nat.mul_succ,pow_add] at h
    rw [pack,shift,ih l]
    simpa [get] using Nat.mod_add_div x (2^b)

theorem band (hf : Small b n f) (hg : Small b n g) :
    (pack b n f &&& pack b n g) = pack b n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have l := hf 0 (by omega)
    have r := hg 0 (by omega)
    rw [pack,pack,pack,← Nat.mod_add_div (_ &&& _) (2^b),Nat.and_div_two_pow,
      Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,Nat.div_eq_of_lt r,
      zero_add,zero_add,ih hf.tail hg.tail]

#print axioms band
end DoubleSix.Lanes
