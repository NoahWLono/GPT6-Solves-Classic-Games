import DoubleSix.StaticMax

/-! Disjoint two-orientation blocks include the permanent names and
all three cube rights. This is an exact reindexing of the full game. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section

def capture (x : Node → ℝ) (b : Position) : Pack :=
  ⟨x (ours b false),-x (ours (turn b) true),x (theirs b false),-x (theirs (turn b) true),
   x (b,false,none),-x (turn b,true,none)⟩

def unpack (u : Position → Pack) : Node → ℝ
  | (b,false,some false) => (u b).x
  | (b,false,some true) => (u b).a
  | (b,false,none) => (u b).c
  | (b,true,some true) => -(u (turn b)).y
  | (b,true,some false) => -(u (turn b)).b
  | (b,true,none) => -(u (turn b)).d

theorem read (u : Position → Pack) (b : Position) : capture (unpack u) b = u b := by
  simp only [capture,ours,theirs,Bool.not_false,Bool.not_true,unpack,twice,neg_neg]

theorem write (x : Node → ℝ) : unpack (capture x) = x := by
  funext s
  rcases s with ⟨b,p,_|(_|_)⟩ <;> cases p <;> simp [capture,unpack,ours,theirs,twice]

theorem increasing {u v : Position → Pack} (h : ∀ b, Below (u b) (v b)) :
    unpack u ≤ unpack v := by
  rintro ⟨b,p,c⟩
  cases p
  · rcases c with _|(_|_)
    · exact (h b).c
    · exact (h b).x
    exact (h b).a
  rcases c with _|(_|_)
  · exact neg_le_neg (h (turn b)).d
  · exact neg_le_neg (h (turn b)).b
  exact neg_le_neg (h (turn b)).y

theorem monotone_capture {x y : Node → ℝ} (h : x ≤ y) (b : Position) :
    Below (capture x b) (capture y b) :=
  ⟨h _,neg_le_neg (h _),h _,neg_le_neg (h _),h _,neg_le_neg (h _)⟩

theorem le_of_blocks {x y : Node → ℝ} (h : ∀ b, Below (capture x b) (capture y b)) : x ≤ y :=
  (write x).ge.trans ((increasing h).trans (write y).le)

variable (j : Bool) (x : Node → ℝ) (b : Position)

theorem before_left :
    F j x (b,false,none) =
      max ((left j x b).c + (left j x b).p*x (turn b,true,none))
          (quote (left j x b) (-x (ours (turn b) true))) := by
  change max (R j x (b,false,none)) (min 1 (2*F j x (theirs b false))) = _
  rw [other_left,separated]
  rfl

theorem before_right :
    -F j x (turn b,true,none) =
      max ((right j x b).c - (right j x b).p*x (b,false,none))
          (quote (right j x b) (x (ours b false))) := by
  change -min (R j x (turn b,true,none)) (max (-1) (2*F j x (theirs (turn b) true))) = _
  rw [← Exchange.negative_max,← Exchange.negative_min,other_right,separated,neg_add,
    neg_neg,mul_neg,neg_neg]
  rfl

theorem bellman :
    capture (F j x) b = update (left j x b) (right j x b) (capture x b) := by
  unfold capture update
  simp only [own_left,own_right,other_left,other_right,before_left,before_right,
    neg_neg,mul_neg,sub_neg_eq_add]

#print axioms bellman
#print axioms write
end
end DoubleSix.PassBlock
