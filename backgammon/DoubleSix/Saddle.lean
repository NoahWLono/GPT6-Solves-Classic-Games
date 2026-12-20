import DoubleSix.Arena
namespace DoubleSix.Arena
open DoubleSix.Rules
open DoubleSix.Bear (rolls sum_mono)

/-- A selector chooses left or right at a binary decision. -/
abbrev Select (X : Type) := Choice X → Choice X → Bool

variable {X : Type}

def pick (p q : Select X) : Choice X → X
| .leaf x => x
| .high l r => if p l r then pick p q l else pick p q r
| .low l r => if q l r then pick p q l else pick p q r

noncomputable def greedy (high : Bool) (f : X → ℝ) : Select X :=
  fun l r => if high then decide (fold f r ≤ fold f l) else decide (fold f l ≤ fold f r)

theorem pick_high (f : X → ℝ) (q : Select X) (t : Choice X) :
    fold f t ≤ f (pick (greedy true f) q t) := by
  induction t with
  | leaf _ => exact le_rfl
  | high l r ih jh =>
    simp only [pick,greedy,if_true,decide_eq_true_eq,fold] at *
    split
    · exact max_le ih (le_trans (by assumption) ih)
    · exact max_le (le_trans (le_of_not_ge (by assumption)) jh) jh
  | low l r ih jh =>
    rw [pick,fold]
    split
    · exact min_le_of_left_le ih
    · exact min_le_of_right_le jh

theorem pick_low (f : X → ℝ) (p : Select X) (t : Choice X) :
    f (pick p (greedy false f) t) ≤ fold f t := by
  induction t with
  | leaf _ => exact le_rfl
  | high l r ih jh =>
    rw [pick,fold]
    split
    · exact le_max_of_le_left ih
    · exact le_max_of_le_right jh
  | low l r ih jh =>
    simp only [pick,greedy,Bool.false_eq_true,if_false,decide_eq_true_eq,fold] at *
    split
    · exact le_min ih (le_trans ih (by assumption))
    · exact le_min (le_trans jh (le_of_not_ge (by assumption))) jh

variable {S : Type} (G : Layout S)

structure Policy where
  pre : ∀ s, Select (Plan G s)
  postRoll : ∀ s, Plan G s → ∀ r, Select (Leaf G s r)

noncomputable def optimal (v : S → ℝ) (high : Bool) : Policy G where
  pre _ := greedy high (post G v)
  postRoll _ _ _ := greedy high (pay G v)

def choosePlan (p q : Policy G) (s : S) (a : Plan G s) : Plan G s :=
  a.elim Sum.inl fun turns => Sum.inr fun r =>
    .leaf (pick (p.postRoll s a r) (q.postRoll s a r) (turns r))

def pairGame (g : Game G) (p q : Policy G) : Game G :=
  fun s => .leaf (choosePlan G p q s (pick (p.pre s) (q.pre s) (g s)))

theorem post_high (v : S → ℝ) (q : Policy G) (s : S) (a : Plan G s) :
    post G v a ≤ post G v (choosePlan G (optimal G v true) q s a) := by
  rcases a with z|t
  · exact le_rfl
  simp only [post,choosePlan,Sum.elim_inr,fold]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_mono _ _ _ (fun r _ => pick_high _ _ (t r))

theorem post_low (v : S → ℝ) (p : Policy G) (s : S) (a : Plan G s) :
    post G v (choosePlan G p (optimal G v false) s a) ≤ post G v a := by
  rcases a with z|t
  · exact le_rfl
  simp only [post,choosePlan,Sum.elim_inr,fold]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_mono _ _ _ (fun r _ => pick_low _ _ (t r))

variable [Fintype S]

noncomputable def value (g : Game G) := (contraction G g).fixedPoint ((T G g)^[2651])

theorem equation (g : Game G) : T G g (value G g) = value G g :=
  (contraction G g).isFixedPt_fixedPoint_iterate

theorem enclose (g : Game G) (l u : S → ℝ) (lo : l ≤ T G g l) (hi : T G g u ≤ u) :
    l ≤ value G g ∧ value G g ≤ u :=
  Stochastic.barriers (contraction G g) (mono G g) lo hi

/-- A single pair of positional policies has the saddle inequalities at
every pre-roll state against all opposing positional selectors. -/
theorem saddle (g : Game G) :
    ∃ p q : Policy G, ∀ d : Policy G,
      value G (pairGame G g d q) ≤ value G g ∧ value G g ≤ value G (pairGame G g p d) := by
  let v := value G g
  let p := optimal G v true
  let q := optimal G v false
  refine ⟨p,q,fun d => ?_⟩
  have fixed := equation G g
  have lower : v ≤ T G (pairGame G g p d) v := by
    intro s
    calc
      v s = T G g v s := congrFun fixed.symm s
      _ ≤ _ := (pick_high (post G v) (d.pre s) (g s)).trans (post_high G v d s _)
  have upper : T G (pairGame G g d q) v ≤ v := by
    intro s
    calc
      _ ≤ T G g v s := (post_low G v d s _).trans (pick_low (post G v) (d.pre s) (g s))
      _ = v s := congrFun fixed s
  exact ⟨(enclose G _ _ _ (equation G _).ge upper).2,
    (enclose G _ _ _ lower (equation G _).le).1⟩

#print axioms saddle
end DoubleSix.Arena
