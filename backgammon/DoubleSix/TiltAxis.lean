import DoubleSix.TiltBridge

/-! The personal-limit opening values are monotone and Lipschitz
in loss price. A single critical ratio therefore exists. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Boundary
open Set

variable {h : ℕ} {r s : ℝ}

def extent (h : ℕ) := 2^(h+1)*3

theorem outside (h : ℕ) : 0 < (extent h : ℝ) := by
  unfold extent
  positivity

theorem compare_W {u v : Units} (start : u.eval 0 ≤ v.eval 0)
    (pay : ∀ p j, 0 < j → j ≤ extent h → u.eval (reward r p j) ≤ v.eval (reward s p j)) :
    u.eval (W h r) ≤ v.eval (W h s) := by
  have right (c : Capped (h+1)) : amount c ≤ 2^(h+1) := price_le (bound c)
  have small (c : Capped (h+1)) : amount c ≤ extent h :=
    (right c).trans (Nat.le_mul_of_pos_right _ (by decide))
  have eq : Twin (trial (h+1) h r) (trial (h+1) h s) Eq u v := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d cd p a
        subst d
        change u.eval (reward r p (Cube.stake (decode c)*Cube.factor a false (decode c))) ≤
          v.eval (reward s p (Cube.stake (decode c)*Cube.factor a false (decode c)))
        rw [DoubleSix.Contest.award_points]
        have e := payout c a (right c)
        exact pay p _ e.1 e.2
      intro c d cd opt
      subst d
      exact Or.inr ⟨opt,pay false (amount c) (Contest.stake_pos c) (small c),rfl⟩
    intro c d cd opt
    subst d
    exact ⟨opt,pay true (amount c) (Contest.stake_pos c) (small c),rfl⟩
  exact eq.opening start rfl

theorem decrease (h : ℕ) (ord : r ≤ s) : W h s ≤ W h r := by
  have e := compare_W (h:=h) (r:=s) (s:=r) (u:=unit) (v:=unit) le_rfl (by
    intro p j _ _
    rw [identity,identity]
    cases p
    · exact le_rfl
    exact neg_le_neg (mul_le_mul_of_nonneg_right ord (Nat.cast_nonneg _)))
  rwa [identity,identity] at e

theorem control (h : ℕ) (ord : r ≤ s) : W h r ≤ W h s + (extent h:ℝ)*(s-r) := by
  have pos := mul_nonneg (outside h).le (sub_nonneg.mpr ord)
  have e := compare_W (h:=h) (r:=r) (s:=s) (u:=unit) (v:=shift ((extent h:ℝ)*(s-r)))
    (by simpa using pos) (by
      intro p j _ le
      rw [identity,shift_eval]
      cases p
      · exact le_add_of_nonneg_right pos
      change -(r*j) ≤ -(s*j)+_
      linarith only [mul_le_mul_of_nonneg_right
        (Nat.cast_le (α:=ℝ) |>.mpr le) (sub_nonneg.mpr ord)])
  rwa [identity,shift_eval] at e

def passes (r : ℝ) : Prop := 1 ≤ r ∧ r ≤ 2 ∧ ∀ h, 0 ≤ W h r
noncomputable def critical := sSup {r : ℝ | passes r}

theorem begin_test : passes 1 := ⟨le_rfl,by norm_num,trial_at_one⟩
theorem nonempty : {r : ℝ | passes r}.Nonempty := ⟨1,begin_test⟩
theorem limited : BddAbove {r : ℝ | passes r} := ⟨2,fun _ r => r.2.1⟩
theorem passes.le (p : passes r) : r ≤ critical := le_csSup limited p
theorem start : 1 ≤ critical := begin_test.le
theorem stop : critical ≤ 2 := csSup_le nonempty fun _ r => r.2.1

theorem threshold : passes critical := by
  refine ⟨start,stop,?_⟩
  intro h
  have cap : critical ≤ critical + W h critical / extent h := by
    apply csSup_le nonempty
    intro a ha
    have t := ha.2.2 h
    rw [← sub_le_iff_le_add',le_div_iff₀ (outside h)]
    linarith only [control h (passes.le ha),t]
  have good : 0 ≤ W h critical / extent h := by linarith only [cap]
  simpa using (le_div_iff₀ (outside h)).mp good

theorem pass_iff (lo : 1 ≤ r) : passes r ↔ r ≤ critical :=
  ⟨passes.le,fun a => ⟨lo,a.trans stop,fun h => (threshold.2.2 h).trans (decrease h a)⟩⟩

#print axioms threshold
end DoubleSix.Tilt
