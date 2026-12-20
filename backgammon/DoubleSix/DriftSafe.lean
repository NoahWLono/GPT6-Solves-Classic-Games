import DoubleSix.DriftKeep

/-! The stronger numerical checks pay for adverse choices within a
specified margin. Signs throughout are those of the roller. -/
namespace DoubleSix.Drift
open DoubleSix.Owned DoubleSix.Unlimited DoubleSix.Full DoubleSix.Rules
open DoubleSix.Arena
open DoubleSix.Bear (rolls sum_mono)
noncomputable section

def Voluntary (j : Bool) (s : Node) (lo hi : Node → ℝ) (w e : ℝ) :=
  price lo s ≤ price (R j hi) s + w + e
def Offer (s : Node) (lo : Node → ℝ) (w e : ℝ) :=
  price lo s ≤ 2*(price lo (afterTake s)+w) + e
def Take (s : Node) (lo : Node → ℝ) (e : ℝ) :=
  2*price lo (afterTake s) ≤ 1+e

structure Safe (k : ℕ) (j : Bool) (lo hi h z : Node → ℝ) (K w e : ℝ) : Prop where
  lower : Directed k j true hi lo
  ordered : Inside k (price lo) (price hi) hi
  pos : 0 < K
  radius : K*w ≤ 1
  nonneg : 0 ≤ w
  switch : 2*w ≤ e
  width : ∀ s, activeRow k s → price hi s - price lo s ≤ w
  weight : ∀ s, activeRow k s → 1 ≤ h s
  probe : Probe k h lo z K
  slack : ∀ s, activeRow k s →
    K*(price (R j z) s-price lo s+(if mayOffer s then 2*e+w else e)) ≤ h s-1
  option : ∀ s, activeRow k s → mayOffer s → Offer s lo w e → Take s lo e →
    2*(h (afterTake s)-1) ≤ h s-1

variable {k : ℕ} {j : Bool} {s : Node} {lo hi h z x : Node → ℝ}
variable {K w e : ℝ} {q : Roll → ℝ}

theorem taken (v : activeRow k s) : activeRow k (afterTake s) :=
  ⟨v.1,by simp [afterTake]⟩

theorem noOffer (s : Node) : ¬mayOffer (afterTake s) := by simp [mayOffer,afterTake]

theorem low (a : Directed k j true hi lo) (v : activeRow k s) :
    price lo s ≤ price (F j hi) s := by
  rcases s with ⟨p,r,_|i⟩
  · exact (v.2 rfl).elim
  cases r
  · exact a.1 p v.1 i
  · exact neg_le_neg (a.2 p v.1 i)

variable (c : Safe k j lo hi h z K w e)
include c

theorem margin : 0 ≤ e := by linarith [c.nonneg,c.switch]

theorem Safe.basic : Checks k j (price lo) (price hi) h z K := by
  refine ⟨c.pos,c.weight,?_,c.probe,?_,?_⟩
  · intro i t
    exact (mul_le_mul_of_nonneg_left (c.width i t) c.pos.le).trans c.radius
  · intro i t
    apply le_trans _ (c.slack i t)
    apply mul_le_mul_of_nonneg_left _ c.pos.le
    apply le_add_of_nonneg_right
    split <;> linarith [c.nonneg,c.switch]
  intro i t m
  by_cases take : Take i lo e
  · by_cases offer : Offer i lo w e
    · exact Or.inr (Or.inr (c.option i t m offer take))
    · right;left
      unfold Offer at offer
      linarith [c.width _ (taken t),margin c]
  · left
    unfold Take at take
    linarith [margin c]

theorem retained (v : activeRow k s) (g : Charge j s lo hi h e q)
    (keep : mayOffer s → Voluntary j s lo hi w e) :
    (rolls.map q).sum/36 ≤ h s-1 := by
  have pos (i : Node) (t : activeRow k i) := zero_le_one.trans (c.weight i t)
  apply (drift v c.pos.le (margin c) pos c.probe c.ordered g).trans
  apply le_trans _ (c.slack s v)
  apply mul_le_mul_of_nonneg_left _ c.pos.le
  split
  next a =>
    have p := keep a
    unfold Voluntary at p
    linarith
  next a =>
    have p := low c.lower v
    rw [roller,if_neg a] at p
    linarith

theorem redouble (v : activeRow k s) (m : mayOffer s) (offer : Offer s lo w e)
    (take : Take s lo e) (g : Charge j (afterTake s) lo hi h e q) :
    2*((rolls.map q).sum/36) ≤ h s-1 :=
  (mul_le_mul_of_nonneg_left (retained c (taken v) g (fun a => (noOffer s a).elim))
    (by norm_num : (0:ℝ) ≤ 2)).trans (c.option s v m offer take)

theorem cubeLoss (v : activeRow k s) (b : Inside k (price lo) (price hi) x) :
    (¬Offer s lo w e → min 1 (2*price x (afterTake s)) + e < price x s) ∧
    (¬Take s lo e → 1+e < 2*price x (afterTake s)) := by
  have g := taken v
  have a := b _ g
  constructor
  · intro f
    unfold Offer at f
    linarith [c.width _ g,(b s v).1,min_le_right (1:ℝ) (2*price x (afterTake s))]
  · intro f
    unfold Take at f
    linarith

theorem playWidth (v : activeRow k s) (b : Inside k (price lo) (price hi) x)
    {r : Roll} (m : Plays s r) :
    play j s r m x ≤ play j s r m hi + w := by
  have ok := preserve v.1 (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases t : finished m.val.2.swap
  · simp [play,Ray.outcome,next,t,pay,c.nonneg]
  · let i : Node := (⟨m.val.2.swap, valid_swap (turn_valid s.1.property.1 m.property),
      turn_unlocked m.property s.1.property.2.1,t⟩,!s.2.1,s.2.2)
    have p : activeRow k i := ⟨⟨ok.2,ok.1⟩,v.2⟩
    simp only [play,Ray.outcome,next,dif_neg t,pay,Sum.elim_inr]
    rw [signNext,signNext s.2.1]
    change -price x i ≤ -price hi i + w
    linarith [(b i p).1,c.width i p]

theorem rollLoss (v : activeRow k s) (b : Inside k (price lo) (price hi) x)
    (bad : ¬Voluntary j s lo hi w e) : price (R j x) s+e < price x s := by
  have a : (rolls.map (fun r => 1*(best j s r x-best j s r hi+ -w))).sum/36 ≤ 0 := by
    have p : (rolls.map (fun r => 1*(best j s r x-best j s r hi+ -w))).sum ≤
        (rolls.map (fun _ => (0 : ℝ))).sum := by
      apply sum_mono
      intro r _
      obtain ⟨m,d⟩ := attained j s r x
      have g : play j s r m hi ≤ best j s r hi := alt j m hi
      linarith [playWidth c v b m]
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    simpa using p
  rw [linear] at a
  unfold Voluntary at bad
  linarith [(b s v).1]

#print axioms Safe.basic
#print axioms retained
#print axioms redouble
#print axioms cubeLoss
#print axioms rollLoss
end
end DoubleSix.Drift
