import DoubleSix.Lanes

/-! One comparison bit above each digit. Subtract from a biased digit
to avoid underflow. Convert the comparison flags to masks. -/
namespace DoubleSix.Lanes
variable {b n i x y : ℕ} {f g : ℕ → ℕ}

def test (x y : ℕ) : ℕ := if y ≤ x then 1 else 0
def diff (b x y : ℕ) := x + 2^b - y

def vmax (b guard low X Y : ℕ) :=
  let z := X + guard - Y
  let flag := z - (z &&& low)
  Y + (z &&& (flag - (flag >>> b)))

theorem compare (a : x < 2^b) (c : y < 2^b) :
    diff b x y - (diff b x y &&& (2^b - 1)) = 2^b * test x y := by
  rw [Nat.and_two_pow_sub_one_eq_mod,test]
  unfold diff
  split
  · rw [show x + 2^b - y = 2^b + (x-y) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : x-y < 2^b)]
    simp
  rw [Nat.mod_eq_of_lt (by omega : x + 2^b - y < 2^b)]
  simp

theorem select (a : x < 2^b) (c : y < 2^b) :
    y + (diff b x y &&& (2^b * test x y - test x y)) = max x y := by
  rw [test]
  unfold diff
  split
  · rw [Nat.mul_one,Nat.and_two_pow_sub_one_eq_mod,
      show x + 2^b - y = 2^b + (x-y) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : x-y < 2^b)]
    omega
  simp
  omega

def splat (b n x : ℕ) := pack (b+1) n (fun _ => x)

theorem flags (hf : Small b n f) (hg : Small b n g) :
    let z := pack (b+1) n (fun i => diff b (f i) (g i))
    z - (z &&& splat b n (2^b-1)) = 2^b * pack (b+1) n (fun i => test (f i) (g i)) := by
  have hd : Small (b+1) n (fun i => diff b (f i) (g i)) := by
    intro i hi
    have := hf i hi
    simp only [diff,pow_succ]
    omega
  have hl : Small (b+1) n (fun _ => 2^b-1) := by
    intro i hi
    have := hf i hi
    simp only [pow_succ]; omega
  dsimp only [splat]
  rw [band hd hl,sub _ (fun i _ => Nat.and_le_left),scale]
  exact agree fun i hi => compare (hf i hi) (hg i hi)

theorem parallel (hf : Small b n f) (hg : Small b n g) :
    vmax b (splat b n (2^b)) (splat b n (2^b-1)) (pack (b+1) n f) (pack (b+1) n g) =
      pack (b+1) n (fun i => max (f i) (g i)) := by
  have z : pack (b+1) n f + splat b n (2^b) - pack (b+1) n g =
      pack (b+1) n (fun i => diff b (f i) (g i)) := by
    rw [splat,add,sub _ (fun i hi => (hg i hi).le.trans (Nat.le_add_left _ _))]
    rfl
  have m : ∀ i < n, test (f i) (g i) ≤ 2^b * test (f i) (g i) := by
    exact fun _ _ => Nat.le_mul_of_pos_left _ (by positivity)
  have hd : Small (b+1) n (fun i => diff b (f i) (g i)) := by
    intro i hi
    have := hf i hi
    simp only [diff,pow_succ]; omega
  have hm : Small (b+1) n (fun i => 2^b * test (f i) (g i) - test (f i) (g i)) := by
    intro i hi
    have := hf i hi
    simp only [pow_succ,test]
    split <;> simp; omega
  simp only [vmax,z,flags hf hg,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (by positivity : 0 < 2^b)]
  rw [scale (b+1) n (2^b),sub _ m,band hd hm,add]
  exact agree fun i hi => select (hf i hi) (hg i hi)

#print axioms parallel
end DoubleSix.Lanes
