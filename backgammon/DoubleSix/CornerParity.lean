import DoubleSix.CornerCap

/-! Exact normalized price when k accepted doubles remain. -/
namespace DoubleSix.Reduced.Corner.Cap
open DoubleSix.Cash
open Place
noncomputable section

def pay (k : ℕ) (s : Place) (b : Bool) : ℝ :=
  match s with
  | barOne | barTwo => if k%2=0 then 1/7 else if b then 2/7 else 1/28
  | ace => 1
  | deuce => if k=0 then 3/5 else if b then 1 else 1/2

def layer (k : ℕ) (z : Key) := signed z.2.1 (pay k z.1 z.2.2)
def value (x : State) := layer x.2 x.1

theorem roll_eq (k : ℕ) (s : Place) (p b : Bool) :
    bell false value (play k s p b) = price false (layer k) p b s := by
  rw [play,Shape.amount]
  exact computes s p b false (layer k)

theorem first (s : Place) (p b : Bool) :
    price false (layer 0) p b s = layer 0 (s,p,b) := by
  cases s <;> cases p <;> cases b <;>
    norm_num [price,edge,layer,pay,signed,best]

set_option maxHeartbeats 2000000 in
theorem no_offer (k : ℕ) (s : Place) (p : Bool) :
    price false (layer k) p false s = layer k (s,p,false) := by
  by_cases h : k=0
  · subst k; exact first _ _ _
  by_cases e : k%2=0 <;> cases s <;> cases p <;>
    norm_num [price,edge,layer,pay,signed,best,h,e]

set_option maxHeartbeats 3000000 in
theorem offer (k : ℕ) (s : Place) (p : Bool) :
    best false p (price false (layer (k+1)) p true s)
      (best false (!p) (signed false (signed p 1)) (2*layer k (s,p,false))) =
      layer (k+1) (s,p,true) := by
  by_cases h : k=0
  · subst k
    cases s <;> cases p <;> norm_num [price,edge,layer,pay,signed,best]
  by_cases e : k%2=0
  · have ne : (k+1)%2 ≠ 0 := by omega
    cases s <;> cases p <;> norm_num [price,edge,layer,pay,signed,best,h,e,ne]
  have ne : (k+1)%2 = 0 := by omega
  cases s <;> cases p <;> norm_num [price,edge,layer,pay,signed,best,h,e,ne]

theorem exact_price : step game false value = value := by
  funext x
  rcases x with ⟨⟨s,p,b⟩,_|k⟩
  · change bell false value (play 0 s p b) = layer 0 (s,p,b)
    rw [roll_eq,first]
  cases b
  · change bell false value (play (k+1) s p false) = layer (k+1) (s,p,false)
    rw [roll_eq,no_offer]
  change best false p (bell false value (play (k+1) s p true))
    (best false (!p) (signed false (signed p 1)) (2*bell false value (play k s p false))) =
    layer (k+1) (s,p,true)
  rw [roll_eq,roll_eq,no_offer,offer]

theorem bounded : ∀ s, |value s| ≤ 3 := by
  rintro ⟨⟨s,p,b⟩,k⟩
  change |signed p (pay k s b)| ≤ 3
  rw [abs_signed]
  cases s <;> simp only [pay] <;> (try split_ifs) <;> norm_num [abs_le]

#print axioms exact_price
end
end DoubleSix.Reduced.Corner.Cap
