import DoubleSix.ConeCenter

/-! Test an entire interval of moving prices with two opposite corners.
Center data play no role. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section

structure Inside (l s u : Data) : Prop where
  lower_p : l.p = s.p
  upper_p : u.p = s.p
  lower_m : l.m ≤ s.m
  upper_m : s.m ≤ u.m
  lower_n : l.n ≤ s.n
  upper_n : s.n ≤ u.n

variable {l s u k t w : Data}

def width (l u k w : Data) := high l w - low k u

theorem Inside.trim (a : Inside l s u) :
    Increase {l with c:=s.c} s ∧ Increase s {u with c:=s.c} :=
  ⟨⟨a.lower_p,a.lower_m,a.lower_n,le_rfl⟩,a.upper_p.symm,a.upper_m,a.upper_n,le_rfl⟩

theorem corners (h : Transient s t) (a : Inside l s u) (b : Inside k t w) :
    high l w ≤ high s t ∧ low t s ≤ low k u := by
  have left : Transient {l with c:=s.c} {w with c:=t.c} := by
    constructor <;> simp only [a.lower_p,b.upper_p] <;> first | exact h.left | exact h.right | exact h.small
  have right : Transient {k with c:=t.c} {u with c:=s.c} := by
    constructor <;> simp only [b.lower_p,a.upper_p] <;> first | exact h.turn.left | exact h.turn.right | exact h.turn.small
  exact ⟨(answer_mono left h a.trim.1 b.trim.2).x,(answer_mono right h.turn b.trim.1 a.trim.2).y⟩

theorem certified (h : Transient s t) (a : Inside l s u) (b : Inside k t w)
    (hit : 0 < width l u k w) :
    Branching s t ∧ width l u k w ≤ starts s t-ends s t := by
  obtain ⟨i,j⟩ := corners h a b
  have q : width l u k w ≤ high s t-low t s := sub_le_sub i j
  have p := (uncertain h).mpr (sub_pos.mp (hit.trans_le q))
  rw [(spread h p).1,(spread h p).2] at q
  exact ⟨p,q⟩

theorem money_test (v : Cash.Board.Solution false) (b : Position) {x : Node → ℝ}
    (fx : F false x=x) (f : Inside l (left false x b) u) (g : Inside k (right false x b) w)
    (hit : 0 < width l u k w) :
    danger b.val ∧ width l u k w ≤ Dance.gap v (ours b false) ∧
    width l u k w ≤ Dance.gap v (b,false,none) := by
  obtain ⟨p,q⟩ := certified (ok (j:=false) x b) f g hit
  exact ⟨(possible fx p).2.2,q.trans (separation v b fx p).2,q.trans (first_double v b fx p)⟩

#print axioms corners
#print axioms certified
#print axioms money_test
end
end DoubleSix.PassBlock
