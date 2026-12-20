import DoubleSix.StaticJoin

namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) (b : Position) {x y : ℝ}

theorem first_bound {z w : Node → ℝ} (up : z ≤ w)
    (a : -y ≤ w (ours (turn b) true))
    (d : -other (right j z b) x ≤ w (theirs (turn b) true)) :
    price (left j z b) (right j z b) x y ≤ F j w (ours b false) := by
  have e := raise_left (j:=j) b up a
  rw [other_left] at e
  rw [own_left]
  apply max_le_max
  · unfold wait
    rw [sub_eq_add_neg,← mul_neg]
    exact add_le_add (moves_mono j up _) (mul_le_mul_of_nonneg_left d (prob _).1)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left e (by norm_num))

theorem second_bound {z w : Node → ℝ} (up : z ≤ w)
    (a : x ≤ w (ours b false))
    (d : other (left j z b) y ≤ w (theirs b false)) :
    -price (right j z b) (left j z b) y x ≤ F j w (ours (turn b) true) := by
  have e := raise_right (j:=j) b up a
  rw [other_right] at e
  apply neg_le.mpr
  rw [own_right]
  apply max_le_max
  · exact sub_le_sub (neg_le_neg (moves_mono j up _)) (mul_le_mul_of_nonneg_left d (prob _).1)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp e) (by norm_num))

theorem post (e : Pair (left j v.high b) (right j v.high b) x y) :
    join v b x y ≤ F j (join v b x y) := by
  have u := upwards v b x y
  have base : v.high ≤ F j (join v b x y) :=
    (show F j v.high=v.high from v.greatest.1).ge.trans (monotone j u)
  obtain ⟨a,d,g,k⟩ := covers v b x y
  intro s
  rw [join]
  split
  next eq =>
    subst s
    exact max_le (base _) (e.first.le.trans (first_bound b u d k))
  split
  next eq =>
    subst s
    exact max_le (base _) ((neg_le_neg e.second.ge).trans (second_bound b u a g))
  split
  next eq =>
    subst s
    exact max_le (base _) (raise_left b u d)
  split
  next eq =>
    subst s
    exact max_le (base _) (raise_right b u a)
  exact base _

theorem exact_pair :
    v.high (ours b false) = high (left j v.high b) (right j v.high b) ∧
    -v.high (ours (turn b) true) = low (left j v.high b) (right j v.high b) := by
  have h := ok (j:=j) v.high b
  have r := bounds h (fixed b v.greatest.1)
  have p := post v b (solution h)
  have up := Dance.topmost v _ (Dance.post_cap p) p
  obtain ⟨a,d,_⟩ := covers v b (high (left j v.high b) (right j v.high b))
    (low (left j v.high b) (right j v.high b))
  exact ⟨le_antisymm r.1 (a.trans (up _)),le_antisymm (neg_le.mp (d.trans (up _))) r.2⟩

#print axioms post
#print axioms exact_pair
end
end DoubleSix.PassBlock
