import DoubleSix.Ray
import DoubleSix.Premium

/-! One legal choice at the maximizing endpoint of a checker decision
or all choices at the minimizing endpoint. The resulting lower bounds
interpolate on the entire segment between two vectors. -/
namespace DoubleSix.Ray
open DoubleSix.Segment DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited DoubleSix.Rules
open DoubleSix.Bear (rolls sum_mono)
open DoubleSix.Executable (terms)
variable {j : Bool} {s : Node} {r : Roll} {a w : Node → ℝ} {t c d : ℝ}

noncomputable def outcome (j : Bool) (s : Node) (r : Roll) (m : Plays s r)
    (x : Node → ℝ) : ℝ :=
  pay _ x (next (terms (unitRoll j)) s s.2.2 r m)

theorem payout (m : Plays s r) :
    outcome j s r m (line t a w) = mix t (outcome j s r m a) (outcome j s r m w) := by
  unfold outcome pay
  cases (next (terms (unitRoll j)) s s.2.2 r m).target with
  | inl x => simp only [pay,Sum.elim_inl,id,mix]; ring
  | inr x => rfl

def Die (j : Bool) (s : Node) (r : Roll) (a w : Node → ℝ) (c d : ℝ) :=
  let cmp := fun m => c ≤ outcome j s r m a ∧ d ≤ outcome j s r m w
  if s.2.1 then ∀ m, cmp m else ∃ m, cmp m

theorem bound (h : Die j s r a w c d) (ht : 0 ≤ t) (le : t ≤ 1) :
    mix t c d ≤ fold (pay _ (line t a w))
      (choices (terms (unitRoll j)) s s.2.2 r) := by
  let z := fold (pay _ (line t a w)) (choices (terms (unitRoll j)) s s.2.2 r)
  obtain ⟨⟨m,hm⟩,all⟩ := all_actions (terms (unitRoll j)) s s.2.2 r (pay _ (line t a w))
  have step (v : Plays s r) (u : c ≤ outcome j s r v a ∧ d ≤ outcome j s r v w) :
      mix t c d ≤ outcome j s r v (line t a w) := by
    rw [payout]
    exact mix_mono ht le u.1 u.2
  by_cases p : s.2.1 = true
  · simp only [Die,p,if_true] at h
    rw [hm]
    exact step m (h m)
  simp only [Die,if_neg p] at h
  obtain ⟨v,f⟩ := h
  exact (step v f).trans (by simpa only [if_neg p] using all v)

def Test (j : Bool) (s : Node) (a w : Node → ℝ) (c d : ℝ) :=
  ∃ f g : Roll → ℝ, c ≤ (rolls.map f).sum / 36 ∧ d ≤ (rolls.map g).sum / 36 ∧
    ∀ r ∈ rolls, Die j s r a w (f r) (g r)

theorem roll (h : Test j s a w c d) (ht : 0 ≤ t) (le : t ≤ 1) :
    mix t c d ≤ R j (line t a w) s := by
  obtain ⟨f,g,hf,hg,u⟩ := h
  let act (r : Roll) := fold (pay _ (line t a w)) (choices (terms (unitRoll j)) s s.2.2 r)
  have tr (l : List Roll) : mix t ((l.map f).sum / 36) ((l.map g).sum / 36) =
      (l.map (fun r => mix t (f r) (g r))).sum / 36 := by
    induction l with
    | nil => simp [mix]
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [add_div (mix t (f r) (g r)),← ih]
      unfold mix
      ring
  apply (mix_mono ht le hf hg).trans
  rw [tr]
  change _ ≤ (rolls.map act).sum/36
  exact div_le_div_of_nonneg_right (sum_mono _ _ _ fun r hr => bound (u r hr) ht le) (by norm_num)

#print axioms roll
end DoubleSix.Ray
