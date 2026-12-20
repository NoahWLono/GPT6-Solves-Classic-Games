import DoubleSix.StakeLimb

/-! Verify the three possible result types at matched and unequal stakes. -/
namespace DoubleSix.Stakes.Limb
open Digits

def price (W p q x y z k : ℕ) : Bool :=
  [1,2,3].all fun f =>
    fits W x y z p q f (k*f) && fits W y x z p q (k*f) f

def large (W p q x y z : ℕ) : Bool :=
  [1,2,3].all fun f =>
    fits W x 0 z p q f 0 && fits W y 0 z p q (2*f) 0

variable {A B W s p q x y z k a b u v : ℕ}

theorem range (t : Tops A B W s p q) (r : price W p q x y z k) :
    Range (win A) (loss B) s (k*s) x y z := by
  simp only [price,List.all_eq_true,Bool.and_eq_true] at r
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,?_⟩
  intro f lo hi
  obtain ⟨c,d⟩ := r f (by simp; omega)
  rw [Nat.mul_comm k s,Nat.mul_assoc]
  refine ⟨fit t c,?_⟩
  rw [add_comm]
  exact fit t d

theorem matched (t : Tops A B W s p q) (r : price W p q x y z 1) :
    Range (win A) (loss B) s s x y z := by
  simpa only [one_mul] using range t r

theorem cap (t : Tops A B W s p q) (r : large W p q x y z) :
    Range (win A) (fun _ => 0) s (2*s) x y z := by
  simp only [large,List.all_eq_true,Bool.and_eq_true] at r
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,?_⟩
  intro f lo hi
  obtain ⟨c,d⟩ := r f (by simp; omega)
  rw [Nat.mul_comm 2 s,Nat.mul_assoc]
  constructor
  · simpa using fit t c
  simpa using fit t d

theorem charge (t : Tops A B W s p q) (le : a ≤ y)
    (r : fits W (y-a) v z p q 1 0) :
    (1:ℝ)*v ≤ (z:ℝ)-(y-a:ℝ)*win A s := by
  have c := fit t r
  rw [mul_one,mul_zero,loss,pow_zero,mul_one,Nat.cast_sub le] at c
  linarith only [c]

abbrev Entry := ℕ × ℕ × ℕ × ℕ

def audit (W s p q x y z : ℕ) : List Entry → Bool
  | [] => false
  | (a,b,u,v)::tail =>
    price W p q x y z 1 && decide (a ≤ y ∧ b ≤ x) &&
    if tail.isEmpty then
      decide (1<s ∧ b=0 ∧ v=0) && fits W (y-a) u z p q 1 0 && price W p q x a u 2
    else
      (if s=1 then decide (x=b ∧ u=0) && fits W (y-a) v z p q 1 0
       else large W p q x y z && price W p q (x-b) (y-a) u 2 && decide (u+v ≤ z))
      && audit W (2*s) (square p W) (square q W) a b v tail

theorem sound {rows : List Entry} (t : Tops A B W s p q)
    (hs : 0 < s) (r : audit W s p q x y z rows) :
    Plan (win A) (loss B) s x y z := by
  induction rows generalizing s p q x y z with
  | nil => simp [audit] at r
  | cons head tail rec =>
    obtain ⟨a,b,u,v⟩ := head
    rw [audit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
    obtain ⟨⟨now,ay,bx⟩,rest⟩ := r
    have sh : (a:ℝ) ≤ y := Nat.cast_le.mpr ay
    have keep (f : Curve) (j : ℕ) (_ : 0 < j) : f j ≤ 1*f j := by simp
    by_cases stop : tail.isEmpty = true
    · rw [if_pos stop,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at rest
      obtain ⟨⟨⟨live,_⟩,cost⟩,endcase⟩ := rest
      exact Plan.stop live (matched t now) sh
        ((range t endcase).scale hs (by omega) zero_le_one (keep _) (keep _) (charge t ay cost))
    rw [if_neg stop,Bool.and_eq_true] at rest
    obtain ⟨cost,next⟩ := rest
    have step := rec t.next (by omega) next
    by_cases one : s=1
    · rw [if_pos one,Bool.and_eq_true,decide_eq_true_eq] at cost
      rw [← cost.1.1] at step
      exact Plan.rise (matched t now) sh (by omega)
        (step.scale (by omega) zero_le_one (keep _) (keep _) (charge t ay cost.2))
    rw [if_neg one,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cost
    have left := range t cost.1.2
    rw [Nat.cast_sub bx,Nat.cast_sub ay] at left
    exact Plan.blend (by omega) (matched t now) (cap t cost.1.1) left step
      (by exact_mod_cast cost.2)

def test (A B W : ℕ) (l : List Entry) : Bool :=
  decide (0<A ∧ 0<B ∧ 0<W ∧ (A+1)^6 ≤ 2*A^6) &&
  audit W 1 (up ((A+1)*W) A) (up (B*W) (B+1)) W W (2*W) l

theorem valid {l : List Entry} (h : test A B W l) : Result A B := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hw,short⟩,p⟩ := h
  have a : 0 < (A:ℝ) := by exact_mod_cast ha
  have b : 0 < (B:ℝ) := by exact_mod_cast hb
  have c : 0 < (W:ℝ) := by exact_mod_cast hw
  have u := add_pos b zero_lt_one
  refine ⟨(lt_div_iff₀ a).mpr (by linarith),div_pos b u,
    (div_le_iff₀ u).mpr (by linarith),?_,?_⟩
  · rw [win,div_pow,div_le_iff₀ (pow_pos a _)]
    exact_mod_cast short
  have plan := sound (Tops.begin (B:=B) ha hw) Nat.one_pos p
  rw [Nat.cast_mul,Nat.cast_ofNat] at plan
  simpa only [div_self c.ne',mul_div_cancel_right₀ _ c.ne'] using divide_plan c plan

#print axioms sound
#print axioms valid
end DoubleSix.Stakes.Limb
