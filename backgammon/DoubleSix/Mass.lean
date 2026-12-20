import DoubleSix.Root
import DoubleSix.Stationary
import DoubleSix.Span

/-! Sufficient conditions for the six-score contraction. The lower and upper
linear forms can be different. They correspond to fixing one side of the
root-optimal policy and optimizing the other side at the current awards. -/

namespace DoubleSix.Series

noncomputable def mass (c : Reward) := dot c (fun _ => 1)
def Nonneg (c : Reward) := ∀ j, Award j → 0 ≤ c j

theorem dot_first {c v : Reward} (hc : Nonneg c) (hv : Nonneg v) :
    c 1 * v 1 ≤ dot c v := by
  have aux (j) (hj : Award j) := mul_nonneg (hc j hj) (hv j hj)
  unfold dot
  repeat' first | exact le_rfl | apply le_add_of_le_of_nonneg | exact aux _ ⟨by decide,by decide⟩

theorem dot_diff (c v w : Reward) :
    dot c (fun j => v j - w j) = dot c v - dot c w := by
  rw [eq_sub_iff_add_eq,← dot_add]
  simp only [sub_add_cancel]

theorem dot_const (c : Reward) (u : ℝ) :
    dot c (fun _ => u) = u * mass c := by
  simpa only [mul_one,mass] using dot_mul c (fun _ => 1) u

theorem lower_mass {c v : Reward} {a l L : ℝ} (pa : 0 ≤ a) (pl : 0 ≤ L) (ll : L ≤ l)
    (hc : Nonneg c) (hv : ∀ j, Award j → l ≤ v j ∧ v j ≤ 1) (big : 1 ≤ mass c)
    (gap : a ≤ c 1 ∨ a ≤ L * (mass c - 1)) :
    a * (v 1 - l) ≤ dot c v - l := by
  have one : Award 1 := ⟨by decide,by decide⟩
  have aux : Nonneg (fun j => v j - l) := fun j h => sub_nonneg.mpr (hv j h).1
  have q := dot_first hc aux
  rw [dot_diff,dot_const] at q
  have b := mul_le_mul_of_nonneg_left big (pl.trans ll)
  rw [mul_one] at b
  rcases gap with g|g
  · exact ((mul_le_mul_of_nonneg_right g (aux 1 one)).trans q).trans (sub_le_sub_left b _)
  have t : l * mass c ≤ dot c v := sub_nonneg.mp
    ((mul_nonneg (hc 1 one) (aux 1 one)).trans q)
  have h : v 1 - l ≤ 1 := (sub_le_self _ (pl.trans ll)).trans (hv _ one).2
  have r := mul_le_mul_of_nonneg_left h pa
  rw [mul_one] at r
  have w := (r.trans g).trans (mul_le_mul_of_nonneg_right ll (sub_nonneg.mpr big))
  rw [mul_sub l,mul_one] at w
  exact w.trans (sub_le_sub_right t _)

theorem upper_mass {c v : Reward} {a u : ℝ} (pa : 0 ≤ a)
    (hc : Nonneg c) (hv : ∀ j, Award j → 0 ≤ v j ∧ v j ≤ u) (small : mass c ≤ 1)
    (gap : a ≤ c 1 ∨ a ≤ 1 - mass c) :
    a * (u - v 1) ≤ u - dot c v := by
  have one : Award 1 := ⟨by decide,by decide⟩
  have pu := (hv _ one).1.trans (hv _ one).2
  have aux : Nonneg (fun j => u - v j) := fun j h => sub_nonneg.mpr (hv j h).2
  have q := dot_first hc aux
  rw [dot_diff,dot_const] at q
  have b := mul_le_mul_of_nonneg_left small pu
  rw [mul_one] at b
  rcases gap with g|g
  · exact ((mul_le_mul_of_nonneg_right g (aux 1 one)).trans q).trans (sub_le_sub_right b _)
  have t : dot c v ≤ u * mass c := sub_nonneg.mp
    ((mul_nonneg (hc 1 one) (aux 1 one)).trans q)
  have r := mul_le_mul_of_nonneg_left (sub_le_self u (hv _ one).1) pa
  have w := r.trans (mul_le_mul_of_nonneg_right g pu)
  rw [mul_comm _ u,mul_sub u,mul_one] at w
  exact w.trans (sub_le_sub_left t _)

structure Atom (G : Opening) (a L : ℝ) : Prop where
  floor : 0 ≤ L
  pos : 0 < a
  cap : a ≤ 1
  lower : ∀ v, (∀ j, Award j → L ≤ v j ∧ v j ≤ 1) →
    ∃ c, Nonneg c ∧ dot c v ≤ G v ∧ 1 ≤ mass c ∧
      (a ≤ c 1 ∨ a ≤ L * (mass c - 1))
  upper : ∀ v, (∀ j, Award j → L ≤ v j ∧ v j ≤ 1) →
    ∃ c, Nonneg c ∧ G v ≤ dot c v ∧ mass c ≤ 1 ∧
      (a ≤ c 1 ∨ a ≤ 1 - mass c)

theorem Atom.bias {G a L x} (law : Atom G a L)
    (step : ∀ n : ℕ, x (n+6) = G (window x (n+6))) :
    Bias x a L 1 := by
  refine ⟨law.pos,law.cap,?_⟩
  intro n l u ll uu h
  let v := window x (n+6)
  have r (j) (hj : Award j) : l ≤ v j ∧ v j ≤ u := by
    unfold Award at hj
    exact h (n+6-j) (by omega) (by omega)
  have t (j) (hj : Award j) := And.intro (ll.trans (r j hj).1) ((r j hj).2.trans uu)
  obtain ⟨c,hc,lc,mc,gc⟩ := law.lower v t
  obtain ⟨d,hd,ud,md,gd⟩ := law.upper v t
  have first : v 1=x (n+5) := rfl
  rw [step n,← first]
  constructor
  · exact (lower_mass law.pos.le law.floor ll hc
      (fun j hj => ⟨(r j hj).1,(t j hj).2⟩) mc gc).trans (sub_le_sub_right lc _)
  · exact (upper_mass law.pos.le hd (fun j hj => ⟨law.floor.trans (t j hj).1,(r j hj).2⟩)
      md gd).trans (sub_le_sub_left ud _)


noncomputable def normalized (P : Reward) (t : ℝ) : Reward := fun n => t^n * P n
noncomputable def weighted (H : Opening) (t : ℝ) : Opening :=
  fun x => H (fun j => t^j * x j)

variable {P : Reward} {H : Opening} {t a : ℝ}

theorem Sequence.rescale (s : Sequence H P) (root : Root H t) (n : ℕ) :
    normalized P t (n+6) = weighted H t (window (normalized P t) (n+6)) := by
  rw [normalized,s.step (show 0 < n+6 by omega),weighted,
    ← s.scale (pow_nonneg (zero_le_one.trans root.1) _)]
  have e (j) (hj : Award j) :
      t^(n+6) * window P (n+6) j = t^j * window (normalized P t) (n+6) j := by
    unfold Award at hj
    simp only [window,normalized,← mul_assoc,← pow_add,show j+(n+6-j)=n+6 by omega]
  exact le_antisymm (s.mono fun j h => (e j h).le) (s.mono fun j h => (e j h).ge)

theorem Sequence.width (s : Sequence H P) (root : Root H t)
    (atom : Atom (weighted H t) a (1/t^5)) (k : ℕ) :
    ∃ l u, 1/t^5 ≤ l ∧ u ≤ 1 ∧ Within (normalized P t) (6*k) l u ∧
      u-l = (1-a^6)^k*(1-1/t^5) := by
  apply (atom.bias (s.rescale root)).blocks
  intro i _ _
  have q := s.geometric root i
  refine ⟨?_,q.1⟩
  rw [normalized,div_le_iff₀ (pow_pos (zero_lt_one.trans_le root.1) _),
    mul_right_comm,← pow_add]
  exact q.2

#print axioms Atom.bias
#print axioms Sequence.width
end DoubleSix.Series
