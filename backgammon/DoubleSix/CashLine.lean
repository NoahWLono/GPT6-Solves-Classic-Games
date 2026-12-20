import DoubleSix.CashWhole
import DoubleSix.Segment

/-! Every ordered decision is affine along the successful charged
segment. The same witness gives effective convergence of the uncharged
iteration without requiring equality of the two extremal prices. -/
namespace DoubleSix.Cash
open DoubleSix.Segment
noncomputable section
variable {S : Type} {i : Bool} {G : Game S} {a v : S → ℝ}

theorem compatible {l r : Tree S} (le : v ≤ a)
    (p : bell i a l < bell i a r → bell i a l < bell i v r)
    (q : bell i a r < bell i a l → bell i a r < bell i v l) :
    Align (bell i a l) (bell i a r) (bell i v l) (bell i v r) := by
  rcases lt_trichotomy (bell i a l) (bell i a r) with h|h|h
  · exact Or.inl ⟨h.le,(bell_mono i le l).trans (p h).le⟩
  · exact (le_total _ _).elim (fun e => Or.inl ⟨h.le,e⟩) (fun e => Or.inr ⟨h.ge,e⟩)
  exact Or.inr ⟨h.le,(bell_mono i le r).trans (q h).le⟩

theorem straight (le : v ≤ a) (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) (t : Tree S)
    (h : preserves i a v t) :
    bell i (line r a v) t = mix r (bell i a t) (bell i v t) := by
  induction t with
  | pay _ => simp only [bell,mix];ring
  | next _ => rfl
  | fork b l u x y =>
    have align := compatible le h.1 h.2.1
    simp only [bell,x h.2.2.1,y h.2.2.2]
    split
    · exact mix_max p q align
    exact mix_min p q align
  | toss d l u x y =>
    simp only [bell,x h.1,y h.2,mix,Prob.mix]
    ring
  | raise t x =>
    simp only [bell,x h,mix]
    ring

namespace Witness
variable (w : Witness G i a)

theorem linear (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) :
    step G i (line r a w.v) = line r a (step G i w.v) := by
  funext s
  exact (straight w.lower r p q _ (w.apart s)).trans
    (congrArg (fun z => mix r z (step G i w.v s)) (congrFun w.fixed s))

def decay := 1-w.d/7

theorem bound_d (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (s : S) : w.d ≤ 7 := by
  have up : step G i w.v ≤ a := (increasing G i w.lower).trans_eq w.fixed
  have e : -4 ≤ w.v s := lo s
  linarith [w.slack s,up s,hi s]

theorem below_one : w.decay < 1 := by unfold decay;linarith [w.pos]

theorem reduces (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3)
    (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) :
    line (r*w.decay) a w.v ≤ step G i (line r a w.v) := by
  rw [w.linear _ p q]
  intro s
  have l : -4 ≤ w.v s := lo s
  have e : a s-w.v s ≤ 7 := by linarith [hi s]
  have g := mul_le_mul_of_nonneg_left e (mul_nonneg p w.pos.le)
  unfold line mix decay
  linarith only [g,mul_le_mul_of_nonneg_left (w.slack s) p]

theorem iterate_lower (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (m : ℕ) :
    line (w.decay^m) a w.v ≤ ordinary G i (w.n+m) := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.add_zero,show line 1 a w.v = w.v by funext t; simp [line,mix]]
    exact w.low
  | succ m ih =>
    intro s
    have p : 0 ≤ w.decay := by unfold decay;linarith [w.bound_d lo hi s]
    rw [pow_succ,← Nat.add_assoc,ordinary,Function.iterate_succ_apply']
    exact ((w.reduces lo hi _ (pow_nonneg p _) (pow_le_one₀ p w.below_one.le)).trans
      (increasing G i ih)) s

theorem effective (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (m : ℕ) (s : S) :
    a s - ordinary G i (w.n+m) s ≤ 7*w.decay^m := by
  have h := w.iterate_lower lo hi m s
  have l : -4 ≤ w.v s := lo s
  have p : 0 ≤ w.decay := by unfold decay;linarith [w.bound_d lo hi s]
  have b : a s-w.v s ≤ 7 := by linarith [hi s]
  unfold line mix at h
  linarith only [h,mul_le_mul_of_nonneg_left b (pow_nonneg p m)]

#print axioms straight
#print axioms effective
end Witness
end
end DoubleSix.Cash
