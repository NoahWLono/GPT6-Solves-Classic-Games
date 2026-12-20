import DoubleSix.DriftGlobal

/-! Verify the weighted stake cost of *all* retained checker decisions
from a single perturbed-price roll. Include the zero charged to a
discarded history in the same test. -/
namespace DoubleSix.Drift
open DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited DoubleSix.Rules
open DoubleSix.Owned (Tray preserve)
open DoubleSix.Ray (outcome)
open DoubleSix.Bear (rolls mass sum_mono)
open DoubleSix.Executable (terms)
noncomputable section

def play (j : Bool) (s : Node) (r : Roll) (m : Plays s r) (x : Node → ℝ) :=
  see s.2.1 (outcome j s r m x)
def best (j : Bool) (s : Node) (r : Roll) (x : Node → ℝ) :=
  see s.2.1 (die j x s r)
def cost (j : Bool) (s : Node) (r : Roll) (m : Plays s r) (h : Node → ℝ) : ℝ :=
  Sum.elim (fun _ => 0) h (next (terms (unitRoll j)) s s.2.2 r m).target
def Kept (j : Bool) (s : Node) (r : Roll) (m : Plays s r) (lo hi : Node → ℝ) (e : ℝ) :=
  best j s r hi ≤ play j s r m lo + e
def Charge (j : Bool) (s : Node) (lo hi h : Node → ℝ) (e : ℝ) (q : Roll → ℝ) :=
  ∀ r ∈ rolls, q r ≤ 0 ∨ ∃ m, Kept j s r m lo hi e ∧ q r ≤ cost j s r m h

variable {k : ℕ} {j : Bool} {s : Node} {r : Roll} {lo hi x z h : Node → ℝ} {e K w : ℝ}

theorem attained (j : Bool) (s : Node) (r : Roll) (x : Node → ℝ) :
    ∃ m, best j s r x = play j s r m x := by
  obtain ⟨m,hm⟩ := (all_actions (terms (unitRoll j)) s s.2.2 r (pay _ x)).1
  exact ⟨m,congrArg (see s.2.1) hm⟩

theorem signNext (p : Bool) (x : ℝ) : see p x = -see (!p) x := by
  cases p <;> simp [see]

theorem shift (u : activeRow k s) (j : Bool) (m : Plays s r)
    (pos : ∀ i, activeRow k i → 0 ≤ h i) (pr : Probe k h lo z K) :
    0 ≤ cost j s r m h ∧ cost j s r m h ≤ K*(play j s r m z-play j s r m lo) := by
  have ok := preserve u.1 (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases a : finished m.val.2.swap
  · simp [cost,play,outcome,next,a,pay]
  · let v : Node := (⟨m.val.2.swap, valid_swap (turn_valid s.1.property.1 m.property),
      turn_unlocked m.property s.1.property.2.1,a⟩,!s.2.1,s.2.2)
    have p : activeRow k v := ⟨⟨ok.2,ok.1⟩,u.2⟩
    simp only [cost,play,outcome,next,dif_neg a,pay,Sum.elim_inr]
    refine ⟨pos v p,?_⟩
    rw [signNext, signNext s.2.1,neg_sub_neg]
    exact pr v p

theorem range (u : activeRow k s) (j : Bool) (m : Plays s r)
    (a : Inside k (price lo) (price hi) x) :
    play j s r m hi ≤ play j s r m x ∧ play j s r m x ≤ play j s r m lo := by
  have ok := preserve u.1 (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases t : finished m.val.2.swap
  · simp [play,outcome,next,t,pay]
  · let v : Node := (⟨m.val.2.swap, valid_swap (turn_valid s.1.property.1 m.property),
      turn_unlocked m.property s.1.property.2.1,t⟩,!s.2.1,s.2.2)
    obtain ⟨p,q⟩ := a v ⟨⟨ok.2,ok.1⟩,u.2⟩
    simp only [play,outcome,next,dif_neg t,pay,Sum.elim_inr]
    rw [signNext,signNext s.2.1,signNext s.2.1]
    exact ⟨neg_le_neg q,neg_le_neg p⟩

theorem lost (u : activeRow k s) (a : Inside k (price lo) (price hi) x)
    {m : Plays s r} (bad : ¬Kept j s r m lo hi e) :
    play j s r m x + e < best j s r x := by
  obtain ⟨t,g⟩ := attained j s r hi
  have f := (range u j m a).2
  exact (add_le_add_right f e).trans_lt ((lt_of_not_ge bad).trans_le
    (g.le.trans ((range u j t a).1.trans (alt j t x))))

theorem linear (j : Bool) (s : Node) (z hi : Node → ℝ) (K e : ℝ) :
    (rolls.map (fun r => K*(best j s r z-best j s r hi+e))).sum/36 =
      K*(price (R j z) s-price (R j hi) s+e) := by
  have a (l : List Roll) :
      (l.map (fun r => K*(best j s r z-best j s r hi+e))).sum/36 =
        K*(see s.2.1 ((l.map (die j z s)).sum/36) -
          see s.2.1 ((l.map (die j hi s)).sum/36) + l.length*e/36) := by
    induction l with
    | nil => simp [see]
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [add_div (K*_ ),ih]
      unfold best see
      split <;> ring
  rw [a,mass.1]
  change _ = K*(see s.2.1 ((rolls.map (die j z s)).sum/36) -
    see s.2.1 ((rolls.map (die j hi s)).sum/36) + e)
  push_cast
  ring

theorem drift (u : activeRow k s) (hk : 0 ≤ K) (he : 0 ≤ e)
    (pos : ∀ i, activeRow k i → 0 ≤ h i) (pr : Probe k h lo z K)
    (ordered : Inside k (price lo) (price hi) hi)
    {q : Roll → ℝ} (g : Charge j s lo hi h e q) :
    (rolls.map q).sum/36 ≤ K*(price (R j z) s-price (R j hi) s+e) := by
  rw [← linear]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro r t
  have f (m : Plays s r) (ok : Kept j s r m lo hi e) :
      cost j s r m h ≤ K*(best j s r z-best j s r hi+e) := by
    apply (shift u j m pos pr).2.trans
    apply mul_le_mul_of_nonneg_left _ hk
    have b : play j s r m z ≤ best j s r z := alt j m z
    unfold Kept at ok
    linarith
  rcases g r t with bad|⟨m,a,b⟩
  · obtain ⟨m,v⟩ := attained j s r hi
    exact bad.trans ((shift u j m pos pr).1.trans
      (f m (v.le.trans ((range u j m ordered).2.trans (le_add_of_nonneg_right he)))))
  · exact b.trans (f m a)

#print axioms drift
#print axioms lost
end
end DoubleSix.Drift
