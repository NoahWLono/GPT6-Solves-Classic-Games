import DoubleSix.StakeSlope

/-! Compare some of the weight at unequal stakes, paying for a change
of relative weights in the continuation that still matches offers. -/
namespace DoubleSix.Stakes.Split

variable {N s : ℕ} {g l : Curve} {p r d a x y u v z : ℝ}

structure Valid (r d u : ℝ) : Prop where
  rate : 1 ≤ r
  lo : 4/5 ≤ d
  hi : d ≤ 1
  pos : 0 ≤ u
  pay : 3*(1-r*d) ≤ u

def cost (p : ℝ) (s : ℕ) (d u : ℝ) := 1+d+u*(p*s)
noncomputable def saved (p : ℝ) (s : ℕ) (r : ℝ) := 1+1/2-(r-1)*(p*s)

section
variable (h : Slope N g l p r) (hs : 0 < s) (sn : 6*s ≤ N)
include h hs sn

theorem compare (t : Valid r d u) :
    Range g l s s 1 d (cost p s d u) := by
  have dp : 0 ≤ d := by linarith only [t.lo]
  have ps := mul_nonneg h.pos (Nat.cast_nonneg s)
  have slack := mul_nonneg t.pos ps
  unfold cost
  refine ⟨zero_le_one,dp,by linarith,?_⟩
  intro f lo hi
  have m := Nat.mul_pos hs lo
  have le : s*f ≤ N := (Nat.mul_le_mul_left s hi).trans (by omega)
  have pos := mul_nonneg h.pos (Nat.cast_nonneg (s*f))
  have num := mul_le_mul_of_nonneg_right t.pay pos
  have bound := mul_le_mul_of_nonneg_left (h.up (Nat.mul_le_mul_left s hi)) t.pos
  rw [Nat.cast_mul (α:=ℝ) s 3,Nat.cast_ofNat] at bound
  have same := mul_le_mul_of_nonneg_right (t.hi.trans t.rate) pos
  have w := (h.win _ m le).2
  have j := (h.loss _ m le).2
  constructor
  · linarith only [w,mul_le_mul_of_nonneg_left j dp,num,bound]
  linarith only [j,mul_le_mul_of_nonneg_left w dp,same,slack]

theorem enough (t : Valid r d u) :
    Range g (fun _ => 0) s (2*s) 1 d (cost p s d u) := by
  have dp : 0 ≤ d := by linarith only [t.lo]
  have slack := mul_nonneg t.pos (mul_nonneg h.pos (Nat.cast_nonneg s))
  have price (i : ℕ) (pos : 0 < i) (le : i ≤ N) : g i ≤ 1 + 1/4 :=
    (h.win i pos le).2.trans (add_le_add_left ((h.up le).trans h.small) 1)
  unfold cost
  refine ⟨zero_le_one,dp,by linarith,?_⟩
  intro f lo hi
  have a := price (s*f) (Nat.mul_pos hs lo)
    ((Nat.mul_le_mul_left s hi).trans (by omega))
  have b := price (2*s*f) (Nat.mul_pos (by omega) lo)
    ((Nat.mul_le_mul_left (2*s) hi).trans (by omega))
  constructor
  · linarith only [a,t.lo,slack]
  linarith only [mul_le_mul_of_nonneg_left b dp,t.hi,slack]

theorem half (hr : 1 ≤ r) (pay : saved p s r ≤ z) : Range g l s (2*s) 1 (1/2) z := by
  unfold saved at pay
  have credit : 0 ≤ z := by
    have a := (h.loss _ hs (by omega)).1.trans (h.loss _ hs (by omega)).2
    linarith only [pay,a,mul_nonneg h.pos (Nat.cast_nonneg s)]
  refine ⟨by norm_num,by norm_num,credit,?_⟩
  intro f lo hi
  have m := Nat.mul_pos hs lo
  have n := Nat.mul_pos (show 0 < 2*s by omega) lo
  have le : s*f ≤ N := (Nat.mul_le_mul_left s hi).trans (by omega)
  have big : 2*s*f ≤ N := (Nat.mul_le_mul_left (2*s) hi).trans (by omega)
  have b := (h.win _ m le).2
  have c := (h.loss _ m le).2
  have j := (h.win _ n big).2
  have w := (h.loss _ n big).2
  have inc := mul_le_mul_of_nonneg_left (h.up (Nat.le_mul_of_pos_right s lo))
    (sub_nonneg.mpr hr)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at *
  constructor <;> linarith only [b,c,j,w,pay,inc]

theorem finish (hr : 1 ≤ r) (top : r ≤ 11/10) (live : 1 < s) :
    Plan g l s 1 (4/5) (cost p s (4/5) (3*(1-r*(4/5)))) := by
  have t : Valid r (4/5) (3*(1-r*(4/5))) :=
    ⟨hr,le_rfl,by norm_num,by linarith,le_rfl⟩
  refine Plan.stop live (compare h hs sn t) (t:=1/2) (by norm_num) (half h hs sn hr ?_)
  have w := (h.win _ hs (by omega)).2
  unfold saved cost
  linarith only [w,mul_le_mul_of_nonneg_right top (mul_nonneg h.pos (Nat.cast_nonneg s)),
    mul_nonneg h.pos (Nat.cast_nonneg s)]

theorem combine (live : 1 < s) (t : Valid r d u)
    (qa : 0 ≤ a) (ca : 0 ≤ 1-a*y) (share : d-a = (1-a*y)*(1/2))
    (fee : 2*a*v ≤ u+(r-1)*(1-a*y))
    (next : Plan g l (2*s) 1 y (cost p (2*s) y v)) :
    Plan g l s 1 d (cost p s d u) := by
  have roll := (half h hs sn t.rate le_rfl).times ca
  have take := next.times qa
  rw [mul_one] at roll take
  rw [← share] at roll
  refine Plan.blend live (compare h hs sn t) (enough h hs sn t) roll take ?_
  have b := mul_le_mul_of_nonneg_right fee (mul_nonneg h.pos (Nat.cast_nonneg s))
  unfold cost saved
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,share]

end
#print axioms combine
end DoubleSix.Stakes.Split
