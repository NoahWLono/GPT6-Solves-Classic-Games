import DoubleSix.StakePlan

/-! A finite comparison from two local slope conditions. At a stake s
the margin e*p*s can pay for a weight change of up to e, because on a
take the stake doubles. -/
namespace DoubleSix.Stakes

structure Rates (r d e : ℝ) : Prop where
  pos : 0 ≤ e
  small : e ≤ 1
  lo : 1/2 ≤ d
  hi : d ≤ 1
  eq : 1+e ≤ r*d
  fin : d+1/2+e ≤ r

structure Slope (N : ℕ) (g l : Curve) (p r : ℝ) : Prop where
  pos : 0 ≤ p
  small : p*N ≤ 1/4
  win : ∀ j : ℕ, 0 < j → j ≤ N → 0 ≤ g j ∧ g j ≤ 1+p*j
  loss : ∀ j : ℕ, 0 < j → j ≤ N → 0 ≤ l j ∧ l j ≤ 1-r*(p*j)

variable {s j N : ℕ} {g l : Curve} {x y z e p d r : ℝ}

theorem Rates.rate (h : Rates r d e) : 1 ≤ r := by
  linarith only [h.lo,h.pos,h.fin]

theorem Slope.up (h : Slope N g l p r) (js : s ≤ j) :
    p*s ≤ p*j := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr js) h.pos

theorem Slope.full (h : Slope N g l p r) (rates : Rates r d e) (js : s ≤ N) :
    e*(p*s) ≤ 1/4 :=
  (mul_le_of_le_one_left (mul_nonneg h.pos (Nat.cast_nonneg _)) rates.small).trans
    ((h.up js).trans h.small)

theorem Slope.sync (h : Slope N g l p r) (rates : Rates r d e)
    (low : d ≤ x) (high : x ≤ 1) (low' : d ≤ y)
    (sj : s ≤ j) (hj : 0 < j) (jn : j ≤ N) :
    x*g j + y*l j ≤ x+y-e*(p*s) := by
  have px : 0 ≤ x := le_trans (by norm_num) (rates.lo.trans low)
  have py : 0 ≤ y := le_trans (by norm_num) (rates.lo.trans low')
  have b := mul_le_mul_of_nonneg_left low' (show 0 ≤ r by linarith only [rates.rate])
  have rise : e ≤ y*r-x := by linarith only [b,rates.eq,high]
  have c := mul_le_mul rise (h.up sj) (mul_nonneg h.pos (Nat.cast_nonneg _))
    (rates.pos.trans rise)
  have a := mul_le_mul_of_nonneg_left (h.win _ hj jn).2 px
  have f := mul_le_mul_of_nonneg_left (h.loss _ hj jn).2 py
  linarith only [a,f,c]

theorem Slope.now (h : Slope N g l p r) (rates : Rates r d e)
    (low : d ≤ x) (high : x ≤ 1) (low' : d ≤ y) (high' : y ≤ 1)
    (hs : 0 < s) (sn : 6*s ≤ N) (aim : x+y-e*(p*s) ≤ z) :
    Range g l s s x y z := by
  have a := rates.lo.trans low
  have b := rates.lo.trans low'
  have c := h.full rates (by omega : s ≤ N)
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro f lo hi
  have p := Nat.mul_pos hs lo
  have lft := Nat.le_mul_of_pos_right s lo
  have up : s*f ≤ N := (Nat.mul_le_mul_left s hi).trans (by omega)
  refine ⟨(h.sync rates low high low' lft p up).trans aim,?_⟩
  linarith only [h.sync rates low' high' low lft p up,aim]

theorem Slope.dead (h : Slope N g l p r) (rates : Rates r d e)
    (low : d ≤ x) (high : x ≤ 1) (low' : d ≤ y) (high' : y ≤ 1)
    (hs : 0 < s) (sn : 6*s ≤ N) (aim : x+y-e*(p*s) ≤ z) :
    Range g (fun _ => 0) s (2*s) x y z := by
  have a := rates.lo.trans low
  have b := rates.lo.trans low'
  have c := h.full rates (by omega : s ≤ N)
  have px : 0 ≤ x := by linarith
  have py : 0 ≤ y := by linarith
  have extra (u : ℝ) (q : 0 ≤ u) (v : u ≤ 1) (j : ℕ) (hj : 0 < j) (jn : j ≤ N) :
      u*g j ≤ u+1/4 := by
    have w := mul_le_mul_of_nonneg_left
      ((h.win _ hj jn).2.trans (add_le_add_left ((h.up jn).trans h.small) 1)) q
    linarith only [w,v]
  refine ⟨px,py,by linarith,?_⟩
  intro f lo hi
  have m := extra x px high _ (Nat.mul_pos hs lo)
    ((Nat.mul_le_mul_left s hi).trans (by omega))
  have n := extra y py high' _ (Nat.mul_pos (show 0 < 2*s by omega) lo)
    ((Nat.mul_le_mul_left (2*s) hi).trans (by omega))
  constructor <;> linarith only [aim,a,b,c,m,n]

theorem Slope.last (h : Slope N g l p r) (rates : Rates r d e)
    (hs : 0 < s) (sn : 6*s ≤ N) (aim : 1+d-e*(p*s) ≤ z) :
    Range g l s (2*s) 1 (1/2) (z-(d-1/2)*g s) := by
  have pay : (1:ℝ) + 1/2 - (r-1)*(p*s) ≤ z-(d-1/2)*g s := by
    have fee := mul_le_mul_of_nonneg_left (h.win _ hs (by omega)).2
      (sub_nonneg.mpr rates.lo)
    have left := mul_le_mul_of_nonneg_right rates.fin (mul_nonneg h.pos (Nat.cast_nonneg s))
    linarith only [aim,fee,left]
  have credit : 0 ≤ z-(d-1/2)*g s := by
    have a := (h.loss _ hs (by omega)).1.trans (h.loss _ hs (by omega)).2
    linarith only [pay,a,mul_nonneg h.pos (Nat.cast_nonneg s)]
  refine ⟨by norm_num,by norm_num,credit,?_⟩
  intro f lo hi
  have m := Nat.mul_pos hs lo
  have n := Nat.mul_pos (show 0 < 2*s by omega) lo
  have u : s*f ≤ N := (Nat.mul_le_mul_left s hi).trans (by omega)
  have v : 2*s*f ≤ N := (Nat.mul_le_mul_left (2*s) hi).trans (by omega)
  have a := (h.win _ m u).2
  have b := (h.loss _ m u).2
  have c := (h.win _ n v).2
  have w := (h.loss _ n v).2
  have inc := mul_le_mul_of_nonneg_left (h.up (Nat.le_mul_of_pos_right s lo))
    (sub_nonneg.mpr rates.rate)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at *
  constructor <;> linarith only [a,b,c,w,pay,inc]

theorem Slope.next (h : Slope N g l p r)
    (hs : 0 < s) (sn : s ≤ N) (ty : x ≤ y) (cost : y-x ≤ e)
    (aim : 1+y-e*(p*s) ≤ z) : 1+x-e*(p*(2*s)) ≤ z-(y-x)*g s := by
  have fee := mul_le_mul_of_nonneg_left (h.win _ hs sn).2 (sub_nonneg.mpr ty)
  have upper := mul_le_mul_of_nonneg_right cost (mul_nonneg h.pos (Nat.cast_nonneg s))
  linarith only [fee,upper,aim]

#print axioms Slope.now
#print axioms Slope.dead
#print axioms Slope.last
end DoubleSix.Stakes
