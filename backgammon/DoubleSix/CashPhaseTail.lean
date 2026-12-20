import DoubleSix.CashBlock
import DoubleSix.CashPhases

/-! Geometric tail starting during a turn. Pay the first tree in
full, then count n complete turns. -/
namespace DoubleSix.Cash
noncomputable section
open Filter Topology
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}

def shortTree (t : Tree S) := ∀ B : ℝ, 3 ≤ B → worst 2 0 (fun _ => B) t ≤ 2*B

theorem drop_pay (B : ℝ) (t : Tree S) :
    worst 2 0 (fun _ => B) t ≤ cash (fun _ => B) t := by
  induction t with
  | pay _ => exact abs_nonneg _
  | next _ => exact le_rfl
  | fork p l r x y => exact max_le_max x y
  | toss d l r x y => exact d.mono x y
  | raise _ h => exact mul_le_mul_of_nonneg_left h (by norm_num)

namespace Board
open DoubleSix.Unlimited
variable {j : Bool}

theorem plain_short {t : Tree Node} (p : plain t) : shortTree t := by
  intro B b
  exact (drop_pay B t).trans (((plain_ok t p).2.2 B b).trans (by linarith))

theorem short {t : Tree Node} (ok : Phase j t) : shortTree t := by
  induction ok with
  | pre s => exact fun B b => (drop_pay _ _).trans ((legal _ _).2.2 B b)
  | rolling s => exact plain_short (plain_roll _ _)
  | played s r _ => exact plain_short (plain_menu _ _ _)
  | offered s ok =>
    intro B b
    have h := (legal j s).2.2 B b
    rw [table,if_pos ok] at h
    exact (drop_pay B _).trans ((le_max_right _ _).trans h)
  | post s _ =>
    intro B b
    exact mul_le_mul_of_nonneg_left ((drop_pay _ _).trans
      ((plain_ok _ (plain_roll j (afterTake s))).2.2 B b)) (by norm_num)
  | opening => exact plain_short (plain_lottery _ (fun _ => plain_menu _ _ _) _)
  | terminal x =>
    intro B b
    change 0 ≤ 2*B
    linarith
  | pending _ h => exact fun B b => (le_max_left _ _).trans (h B b)
  | alternative _ h => exact fun B b => (le_max_right _ _).trans (h B b)

end Board

namespace Witness
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)
variable (ok : Rules G) (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3)

include lo hi in
theorem partial_bound {t : Tree S} (ht : shortTree t) (c : Mode) (d : D) (h : w.possible c) :
    one i w.actor τ 2 0 (w.cap f) t c d ≤ 2*w.limit f := by
  have k : ∀ s c d, w.possible c → w.cap f s c d ≤
      (flat (D:=D) (C:=Mode) (fun _ => w.limit f)) s c d := w.bounded f lo hi
  exact (w.restricted τ k _ _ _ h).trans
    ((one_worst _ _ _ (by norm_num) _ _ le_rfl _ _ _).trans (ht _ (w.ample f)))

include ok lo hi in
theorem partial_paid {p : ℝ → ℝ} (hp : p ≤ abs) (n m : ℕ)
    {t : Tree S} (ht : shortTree t) (c : Mode) (d : D) (h : w.possible c) :
    Entry.charge G i w.actor τ p (n+m) t c d - Entry.charge G i w.actor τ p n t c d ≤
      w.ratio f ^ n * (2*w.limit f) := by
  unfold Entry.charge paid
  rw [run_comp,split]
  have plus := one_add i w.actor τ 2 p 0 (paid G i w.actor τ p n)
    (run G i w.actor τ 2 0 (paid G i w.actor τ p m) n) t c d
  rw [add_zero] at plus
  unfold paid at plus
  rw [plus,add_sub_cancel_left]
  have lim : ∀ s c d, w.possible c →
      run G i w.actor τ 2 0 (paid G i w.actor τ p m) n s c d ≤
        ((w.ratio f ^ n) • w.cap f) s c d := fun s z y hz =>
    (run_mono _ _ _ _ (by norm_num) le_rfl (w.covered f τ ok hp m) n s z y).trans
      (w.future f τ ok lo hi n s z y hz)
  refine (w.restricted τ lim _ _ _ h).trans ?_
  have sc := one_scale i w.actor τ 2 (w.ratio f ^ n) 0 (w.cap f) t c d
  rw [smul_zero] at sc
  rw [sc]
  exact mul_le_mul_of_nonneg_left (w.partial_bound f τ lo hi ht c d h)
    (pow_nonneg (w.range f).1 _)

#print axioms Board.short
#print axioms partial_paid
end Witness
end
end DoubleSix.Cash
