import DoubleSix.Exponential

/-! No gap by a factor of 36 above a positive cubeless win probability.
A gap would allow killing all sufficiently small chances, contradicting
the Bellman comparison principle. This includes arbitrary contact cycles. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls sum_mono)
noncomputable section

abbrev Spot := State Unit
def probabilityOf := value _ (game frozen)
def chooseRoll (x : Spot → ℝ) (s : Spot) (r : Roll) :=
  fold (pay _ x) (choices frozen s () r)

theorem total (x : Spot → ℝ) (s : Spot) :
    T _ (game frozen) x s = (rolls.map (chooseRoll x s)).sum / 36 := rfl

theorem atRoll (x : Spot → ℝ) (s : Spot) (r : Roll) :
    (∃ t : Plays s r, chooseRoll x s r = pay _ x (next frozen s () r t)) ∧
    ∀ t : Plays s r, if s.2.1 then chooseRoll x s r ≤ pay _ x (next frozen s () r t)
                     else pay _ x (next frozen s () r t) ≤ chooseRoll x s r :=
  all_actions frozen s () r _

theorem positiveRoll {x : Spot → ℝ} (nn : ∀ s, 0 ≤ x s) (s : Spot) (r : Roll) :
    0 ≤ chooseRoll x s r := by
  obtain ⟨t,h⟩ := (atRoll x s r).1
  rw [h]
  by_cases f : finished t.val.2.swap
  · simp only [next,f,dif_pos,pay,Sum.elim_inl,id,frozen]
    split <;> norm_num
  simp only [next,f,dif_neg,pay,Sum.elim_inr]
  exact nn _

theorem summand (f : Roll → ℝ) (nn : ∀ i, 0 ≤ f i) (l : List Roll) :
    0 ≤ (l.map f).sum ∧ ∀ i ∈ l, f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    refine ⟨add_nonneg (nn i) ih.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e|m
    · exact e ▸ le_add_of_nonneg_right ih.1
    exact (ih.2 _ m).trans (le_add_of_nonneg_left (nn i))

theorem fair_nonnegative (s : Spot) : 0 ≤ probabilityOf s := by
  have lo : (fun _ : Spot => (0:ℝ)) ≤ T _ (game frozen) (fun _ => 0) := by
    intro v
    rw [total]
    exact div_nonneg (summand _ (positiveRoll (fun _ => le_rfl) v) rolls).1 (by norm_num)
  exact (enclose _ (game frozen) _ _ lo (equation _ _).le).1 s

def clip (z : ℝ) (s : Spot) := if probabilityOf s ≤ z then 0 else probabilityOf s

variable {z : ℝ}
theorem clip_le (z : ℝ) : clip z ≤ probabilityOf := by
  intro s
  unfold clip
  split
  · exact fair_nonnegative _
  exact le_rfl

theorem cutLeaf (small : 36*z < 1) (gap : ∀ s, probabilityOf s ≤ 36*z → probabilityOf s ≤ z)
    (s : Spot) (r : Roll) (t : Plays s r) (low : pay _ probabilityOf (next frozen s () r t) ≤ 36*z) :
    pay _ (clip z) (next frozen s () r t) ≤ 0 := by
  by_cases f : finished t.val.2.swap
  · simp only [next,f,dif_pos,pay,Sum.elim_inl,id,frozen] at low ⊢
    split at low <;> split <;> first | contradiction | exact le_rfl | linarith only [small,low]
  simp only [next,f,dif_neg,pay,Sum.elim_inr] at low ⊢
  suffices all : ∀ i, probabilityOf i ≤ 36*z → clip z i ≤ 0 from all _ low
  intro i hi
  rw [clip,if_pos (gap i hi)]

theorem cutRoll (small : 36*z < 1) (gap : ∀ s, probabilityOf s ≤ 36*z → probabilityOf s ≤ z)
    (s : Spot) (r : Roll) (low : chooseRoll probabilityOf s r ≤ 36*z) :
    chooseRoll (clip z) s r ≤ 0 := by
  have a := atRoll probabilityOf s r
  have b := atRoll (clip z) s r
  cases who : s.2.1 with
  | true =>
    obtain ⟨t,h⟩ := a.1
    have e := b.2 t
    rw [if_pos who] at e
    exact e.trans (cutLeaf small gap _ _ t (h.ge.trans low))
  | false =>
    obtain ⟨t,h⟩ := b.1
    have e := a.2 t
    rw [who,if_neg (by decide)] at e
    exact h.le.trans (cutLeaf small gap _ _ t (e.trans low))

theorem no_gap (small : 36*z < 1) (s : Spot) (live : 0 < probabilityOf s)
    (low : probabilityOf s ≤ z) : ∃ t, z < probabilityOf t ∧ probabilityOf t ≤ 36*z := by
  by_contra! empty
  have gap : ∀ t, probabilityOf t ≤ 36*z → probabilityOf t ≤ z :=
    fun t h => le_of_not_gt fun g => not_lt_of_ge h (empty t g)
  have fixed : T _ (game frozen) probabilityOf = probabilityOf := equation _ _
  have hi : T _ (game frozen) (clip z) ≤ clip z := by
    intro t
    by_cases low' : probabilityOf t ≤ z
    · rw [clip,if_pos low',total]
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      have f := congrFun fixed t
      rw [total] at f
      have bound := (div_le_iff₀ (by norm_num : (0:ℝ)<36)).mp (f.le.trans low')
      rw [mul_comm] at bound
      have lt (r) (m : r ∈ rolls) :=
        cutRoll small gap t r (((summand _ (positiveRoll fair_nonnegative t) rolls).2 r m).trans bound)
      have le := sum_mono rolls (chooseRoll (clip z) t) (fun _ => 0) lt
      simpa only [List.map_const',List.sum_replicate,smul_zero] using le
    rw [clip,if_neg low']
    exact (mono _ (game frozen) (clip_le z) t).trans (congrFun fixed t).le
  have e := (enclose _ (game frozen) _ _ fixed.ge hi).2 s
  rw [clip,if_pos low] at e
  exact not_lt_of_ge e live

#print axioms no_gap
end
end DoubleSix.Exponential
