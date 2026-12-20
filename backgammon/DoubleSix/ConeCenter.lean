import DoubleSix.ConeExtrema

/-! The upper local endpoint is attained by offering. Ordinary center
can exercise that same option, and its lower guarantee is bounded by
the roller-owned lower guarantee. This transfers the full local spread
to the first double as well. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section
variable {s t : Data} (h : Transient s t)
include h

theorem raised (p : Branching s t) :
    high s t = quote s (low s t) := by
  have d := ((simplify h _ _).mp (solution h).first)
  rw [response,row_eq] at d
  have w : base s t < high s t := by
    rw [(spread h p).2]
    exact lt_of_le_of_lt (by rw [ends,response,row_eq];exact le_max_left _ _) ((exposed h).mp p).1
  exact d.trans (max_eq_right ((lt_max_iff.mp (w.trans_eq d)).resolve_left (lt_irrefl _)).le)

theorem half (p : Branching s t) (a : s.m ≤ s.n) (b : t.m ≤ t.n) :
    starts s t-ends s t ≤ 1/2 := by
  have d : base s t ≤ ends s t := by rw [ends,response,row_eq];exact le_max_left _ _
  have k := ((exposed h).mp p).1
  have r := premium h a b
  have z := (spread h p).2.symm.trans (raised h p)
  rw [quote] at z
  have step : starts s t ≤ 1 := z.le.trans (min_le_left _ _)
  have y : base t s ≤ low s t := by
    rw [low,response,row_eq]; exact le_max_left _ _
  have t0 : other s (low s t) ≤ other s (base t s) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left y h.left) _
  linarith [z.le.trans (min_le_right _ _)]

omit h in
theorem first_double (v : Cash.Board.Solution false) (b : Position) {x : Node → ℝ}
    (fx : F false x=x) (p : Branching (left false x b) (right false x b)) :
    let w := starts (left false x b) (right false x b) -
             ends (left false x b) (right false x b)
    w ≤ v.high (b,false,none)-v.low (b,false,none) := by
  have g := ok (j:=false) x b
  have k := (bound_second v b fx).2
  have r := min_le_min (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2))
  have hi := r.trans (Dance.center_offer v.greatest.1 b)
  have lo := (Dance.center_floor v.least.1 b).trans (bound_first v b fx).1
  rw [(spread g p).1] at lo
  refine sub_le_sub ?_ lo
  rw [← (spread g p).2,raised g p]
  exact hi

#print axioms raised
#print axioms half
#print axioms first_double
end
end DoubleSix.PassBlock
