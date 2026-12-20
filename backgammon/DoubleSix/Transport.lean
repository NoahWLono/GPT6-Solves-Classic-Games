import DoubleSix.Extrema

/-! Transport of a rolled turn between contexts. Only the terminal award
and the continuation at the post-response cube enter the comparison. -/
namespace DoubleSix.Transport
open DoubleSix.Arena DoubleSix.Full DoubleSix.Rules
open DoubleSix.Bear (rolls sum_mono)

variable {X Y Z : Type}

theorem tree_le (p : Bool) (f : X → ℝ) (g : Y → ℝ) (u : Z → X) (v : Z → Y)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ z, f (u z) ≤ a * g (v z)) (x : Z) (ys : List Z) :
    fold f (tree p (u x) (ys.map u)) ≤ a * fold g (tree p (v x) (ys.map v)) := by
  induction ys with
  | nil => exact h x
  | cons y ys ih =>
    cases p <;> simp only [List.map_cons,tree,Bool.false_eq_true,if_true,if_false,fold]
    · rw [mul_max_of_nonneg _ _ ha]
      exact max_le_max (h y) ih
    · rw [mul_min_of_nonneg _ _ ha]
      exact min_le_min (h y) ih

theorem tree_ge (p : Bool) (f : X → ℝ) (g : Y → ℝ) (u : Z → X) (v : Z → Y)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ z, a * g (v z) ≤ f (u z)) (x : Z) (ys : List Z) :
    a * fold g (tree p (v x) (ys.map v)) ≤ fold f (tree p (u x) (ys.map u)) := by
  induction ys with
  | nil => exact h x
  | cons y ys ih =>
    cases p <;> simp only [List.map_cons,tree,Bool.false_eq_true,if_true,if_false,fold]
    · rw [mul_max_of_nonneg _ _ ha]
      exact max_le_max (h y) ih
    · rw [mul_min_of_nonneg _ _ ha]
      exact min_le_min (h y) ih

variable {C D : Type} (r : Terms C) (t : Terms D)
noncomputable def roll (x : State C → ℝ) (b : Position) (p : Bool) (c : C) : ℝ :=
  post _ x (s:=(b,p,c)) (.inr (choices r (b,p,c) c))

theorem scaled_post (x : State C → ℝ) (y : State D → ℝ) (b : Position) (p : Bool)
    (old c : C) (d : D) {a : ℝ} (ha : 0 ≤ a)
    (win : ∀ l, r.win p c l = a * t.win p d l)
    (tail : ∀ q i, x (q,i,c) = a * y (q,i,d)) :
    post _ x (s:=(b,p,old)) (.inr (choices r (b,p,old) c)) = a * roll t y b p d := by
  let s : State C := (b,p,old)
  let w : State D := (b,p,d)
  have eq (z : Roll) (m : Plays s z) :
      pay _ x (next r s c z m) = a * pay _ y (next t w d z m) := by
    by_cases h : finished m.val.2.swap
    · simp only [next,h,dif_pos,pay,Sum.elim_inl,id]
      exact win _
    · simp only [next,h,dif_neg,pay,Sum.elim_inr]
      exact tail _ _
  have each (z : Roll) :
      fold (pay _ x) (choices r s c z) = a * fold (pay _ y) (choices t w d z) := by
    apply le_antisymm
    · exact tree_le p _ _ (next r s c z) (next t w d z) ha
        (fun m => (eq z m).le) (base s z) _
    · exact tree_ge p _ _ (next r s c z) (next t w d z) ha
        (fun m => (eq z m).ge) (base s z) _
  change (rolls.map (fun z => fold (pay _ x) (choices r s c z))).sum / 36 =
    a * ((rolls.map (fun z => fold (pay _ y) (choices t w d z))).sum / 36)
  rw [← mul_div_assoc]
  congr 1
  generalize rolls = l
  induction l with
  | nil => simp
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,mul_add,ih,each z]

theorem normalize (x : State C → ℝ) (b : Position) (p : Bool) (old c : C) :
    post _ x (s:=(b,p,old)) (.inr (choices r (b,p,old) c)) = roll r x b p c := by
  simpa only [one_mul] using scaled_post r r x x b p old c c (by norm_num : (0:ℝ) ≤ 1)
    (fun l => (one_mul _).symm) (fun _ _ => (one_mul _).symm)

theorem scaled (x : State C → ℝ) (y : State D → ℝ) (b : Position) (p : Bool)
    (c : C) (d : D) {a : ℝ} (ha : 0 ≤ a)
    (win : ∀ l, r.win p c l = a * t.win p d l)
    (tail : ∀ q i, x (q,i,c) = a * y (q,i,d)) :
    roll r x b p c = a * roll t y b p d :=
  scaled_post r t x y b p c c d ha win tail

theorem local_mono (x y : State C → ℝ) (b : Position) (p : Bool) (c : C)
    (tail : ∀ q i, x (q,i,c) ≤ y (q,i,c)) : roll r x b p c ≤ roll r y b p c := by
  let s : State C := (b,p,c)
  unfold roll post
  simp only [Sum.elim_inr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro z _
  refine le_trans ?_ (one_mul _).le
  apply tree_le p _ _ (next r s c z) (next r s c z) (by norm_num : (0:ℝ) ≤ 1)
  intro m
  by_cases h : finished m.val.2.swap
  · simp [pay,next,h]
  · simp only [next,h,dif_neg,pay,Sum.elim_inr,one_mul]
    exact tail _ _

theorem formula (x : State C → ℝ) (b : Position) (p : Bool) (c : C) :
    T _ (game r) x (b,p,c) =
      if r.canOffer p c then
        if p then min (roll r x b p c) (max (r.pass p c) (roll r x b p (r.accepted p c)))
        else max (roll r x b p c) (min (r.pass p c) (roll r x b p (r.accepted p c)))
      else roll r x b p c := by
  unfold T game
  dsimp only
  split
  · split <;> simp only [fold,normalize] <;> rfl
  · rfl

#print axioms scaled
end DoubleSix.Transport
