import DoubleSix.ConeSplit

/-! The option to redouble helps the owner on the nonempty rolls.
This restricts the portion of exit-price space on which a change
of selected root is possible. -/
namespace DoubleSix.PassBlock
noncomputable section
variable {s t : Data} (h : Transient s t)

def Profit (s t : Data) : Prop :=
  0 < base s t ∧ base s t < 1 ∧ base s t < 2*other s (base t s)

include h
theorem carry :
    other s (base t s)*(1-s.p*t.p) = s.m - s.p*t.n := by
  have div := sub_pos.mpr h.small
  unfold other base
  rw [mul_comm t.p s.p]
  field_simp
  ring

theorem premium (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    other s (base t s) ≤ base s t := by
  change other s (base t s) ≤ (s.n-s.p*t.m)/(1-s.p*t.p)
  rw [le_div_iff₀ (sub_pos.mpr h.small),carry h]
  exact sub_le_sub a (mul_le_mul_of_nonneg_left b h.left)

theorem profits (p : Branching s t) (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    Profit s t := by
  have e := ((exposed h).mp p).1
  have k : base s t < starts s t :=
    lt_of_le_of_lt (by rw [ends,response,row_eq];exact le_max_left _ _) e
  rw [starts,response,row_eq] at k
  have w := lt_min_iff.mp ((lt_max_iff.mp k).resolve_left (lt_irrefl _))
  exact ⟨by linarith [show s.m-s.p*base t s ≤ base s t from premium h a b],
    w.1,w.2⟩

theorem exit_positive (p : Branching s t) (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    0 < s.m := by
  obtain ⟨g,_,k⟩ := profits h p a b
  have y := (profits h.turn (p.turn h) b a).1
  unfold other at k
  linarith [mul_nonneg h.left y.le]

theorem narrow (p : Branching s t) (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    s.p*(2*t.n-t.m) < 2*s.m-s.n := by
  have q := (profits h p a b).2.2
  have e := mul_lt_mul_of_pos_right q (sub_pos.mpr h.small)
  have x : base s t*(1-s.p*t.p)=s.n-s.p*t.m := div_mul_cancel₀ _ (sub_pos.mpr h.small).ne'
  rw [x,mul_assoc,carry h] at e
  linarith

theorem faces_opposed (p : Branching s t) (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    s.p*t.n < s.m ∧ t.p*s.n < t.m := by
  constructor
  · linarith [narrow h p a b,mul_le_mul_of_nonneg_left b h.left]
  linarith [narrow h.turn (p.turn h) b a,mul_le_mul_of_nonneg_left a h.right]

#print axioms premium
#print axioms profits
#print axioms exit_positive
#print axioms faces_opposed
end
end DoubleSix.PassBlock
