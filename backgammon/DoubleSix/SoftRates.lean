import DoubleSix.SoftExtend
import DoubleSix.CapStabilize

/-! Two-sided approximation at finite caps, with no constant depending
on the number of positions. -/
namespace DoubleSix.Exponential
open DoubleSix.Full Real
noncomputable section
variable {h : ℕ} {a b ε : ℝ}

theorem rental (hp : 0 < h) (eps : 0 < ε) (tall : log 2 ≤ 2^h*ε)
    (gain : ε ≤ a) (loss : 0 ≤ b) :
    Budget (exp a) (exp (-b)) (exp (-(b+ε))) h := by
  have pos := eps.le.trans gain
  refine ⟨hp,one_le_exp_iff.mpr pos,(exp_pos _).le,
    exp_le_exp.mpr (by linarith only [eps]),exp_le_one_iff.mpr (neg_nonpos.mpr loss),?_,?_⟩
  · rw [← Real.exp_nat_mul,← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    push_cast
    exact tall.trans (mul_le_mul_of_nonneg_left gain (by positivity))
  intro s size
  have y : (2:ℝ)^h ≤ s := by exact_mod_cast size
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  calc
    _ = exp (log 2 + s*(-(b+ε))) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [tall,mul_le_mul_of_nonneg_right y eps.le])

end
end DoubleSix.Exponential

namespace DoubleSix.CapRate
open DoubleSix.Exponential DoubleSix.Surface Real
noncomputable section
variable {h k : ℕ} {a b x y ε : ℝ}

theorem transfer (hp : 0 < h) (inc : h < k) (eps : 0 < ε) (tall : log 2 ≤ 2^h*ε)
    (gain : ε ≤ a) (ok : (family k).accepts a b ∨ MatchRate.family.accepts a b) :
    (family k).accepts a (b+ε) ∧ MatchRate.family.accepts a (b+ε) := by
  have ap := eps.trans_le gain
  have win := one_lt_exp_iff.mpr ap
  have small : 0 ≤ b ∧ Full.openingValue (extended h (exp a) (exp (-b))) ≤ 1 := by
    rcases ok with ok|ok
    · refine ⟨((family k).box ok).2.2,?_⟩
      rcases ok with ⟨rfl,_⟩|test
      · exact (lt_irrefl _ ap).elim
      exact (greater _ _ inc).trans test.proof
    refine ⟨(MatchRate.family.box ok).2.2,?_⟩
    rcases ok with ⟨rfl,_⟩|test
    · exact (lt_irrefl _ ap).elim
    exact test.extended_le _
  have r := rental hp eps tall gain small.1
  have p := r.opening.trans small.2
  exact ⟨Or.inr ⟨win,exp_pos _,r.ge.trans r.top,(less _ _ inc.le).trans p⟩,
    Or.inr ⟨win,exp_pos _,r.ge.trans r.top,h,p⟩⟩

theorem charge (f g : Family) (px : 0 ≤ x) (py : 0 ≤ y)
    (same : ∀ a b, ε ≤ a → f.accepts a b → g.accepts a (b+ε)) :
    support f x y ≤ max (ε*x) (support g x y+ε*y) := by
  apply maximal
  intro a b ok
  rcases le_total ε a with h|h
  · apply le_trans _ (le_max_right _ _)
    have z := (face (same a b h ok)).price x y px py
    unfold line at z ⊢
    linarith only [z]
  exact (sub_le_self _ (mul_nonneg (f.box ok).2.2 py)).trans
    ((mul_le_mul_of_nonneg_right h px).trans (le_max_left _ _))

theorem nearby (hp : 0 < h) (inc : h < k) (eps : 0 < ε) (tall : log 2 ≤ 2^h*ε)
    (px : 0 ≤ x) (py : 0 ≤ y) :
    |rate k x y - MatchRate.rate x y| ≤ ε*x := by
  rcases le_total x y with le|le
  · rw [zero k px py le,MatchRate.zero px py (le.trans (le_mul_of_one_le_left py Tilt.start)),
        sub_self,abs_zero]
    exact mul_nonneg eps.le px
  have lift := mul_le_mul_of_nonneg_left le eps.le
  have p := charge (family k) MatchRate.family px py (ε:=ε)
    (fun _ _ hi ok => (transfer hp inc eps tall hi (Or.inl ok)).2)
  have q := charge MatchRate.family (family k) px py (ε:=ε)
    (fun _ _ hi ok => (transfer hp inc eps tall hi (Or.inr ok)).1)
  have r := p.trans (max_le (le_add_of_nonneg_left (nn MatchRate.family px py))
    (add_le_add_left lift _))
  have s := q.trans (max_le (le_add_of_nonneg_left (nn (family k) px py))
    (add_le_add_left lift _))
  exact abs_sub_le_iff.mpr ⟨by unfold rate MatchRate.rate;linarith only [r],
    by unfold rate MatchRate.rate;linarith only [s]⟩

theorem small_cap {h : ℕ} (hp : 0 < h) (px : 0 ≤ x) (py : 0 ≤ y) :
    |rate (h+1) x y - MatchRate.rate x y| ≤ log 2/2^h*x := by
  have p : 0 < log 2 := log_pos (by norm_num)
  exact nearby hp (Nat.lt_succ_self h) (by positivity)
    (by rw [mul_div_cancel₀ _ (by positivity)]) px py

#print axioms transfer
#print axioms small_cap
end
end DoubleSix.CapRate
