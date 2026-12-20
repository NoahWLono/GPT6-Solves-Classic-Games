import DoubleSix.Sound
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DoubleSix.Bear
abbrev Roll := Nat × Nat

theorem sum_mono (l : List Roll) (f g : Roll → ℝ)
    (h : ∀ r ∈ l, f r ≤ g r) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun r hr => h _ (List.mem_cons_of_mem _ hr)))

theorem complements (l : List Roll) (g : Roll → Nat) :
    (l.map fun r => (scale:ℝ) - g r).sum =
      (l.length:ℝ) * scale - ((l.map g).sum:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons, Nat.cast_add, Nat.cast_one,ih]
    ring

def branch (v : Values) (a b : Side) (r : Roll) : ℝ := scale - (best v a b r : ℝ)

theorem roll_mean {v : Values} (hv : Valid v) {a b : Side} (ha : live a) (hb : live b) :
    (rolls.map (branch v a b)).sum / 36 = (v a b : ℝ) := by
  unfold branch
  rw [complements,mass.1]
  have eq := congrArg (fun n : Nat => (n:ℝ)) (hv.2 a b ha hb).1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at eq ⊢
  linarith

/-- Finite play trees with one policy constrained. The Boolean is true iff the
roller is the constrained player. Continuations may differ at each occurrence
of a position. Payoffs are scaled win probabilities from the roller's view. -/
inductive Play (v : Values) : Bool → Side → Side → ℝ → Prop
| done (p a) : Play v p a (0,0) 0
| move {p a b} (ha : live a) (hb : live b) (f : Roll → ℝ)
    (choose : ∀ r : Roll, r ∈ rolls → Side)
    (ok : ∀ r (hr : r ∈ rolls), choose r hr ∈ ends a r.1 r.2 ∧
      (p = true → v b (choose r hr) = best v a b r))
    (go : ∀ r (hr : r ∈ rolls), Play v (!p) b (choose r hr) (scale - f r)) :
    Play v p a b ((rolls.map f).sum / 36)
| mix {p a b x y} (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (left : Play v p a b x) (right : Play v p a b y) :
    Play v p a b (t*x+(1-t)*y)

theorem security {v : Values} (hv : Valid v) {p a b x} (h : Play v p a b x) (ha : live a) :
    (p = true → (v a b:ℝ) ≤ x) ∧ (p = false → x ≤ (v a b:ℝ)) := by
  induction h with
  | done p a => rw [hv.1 a ha,Nat.cast_zero]; simp
  | @move p a b ha' hb f choose ok go ih =>
    rw [← roll_mean hv ha' hb]
    constructor
    · intro hp
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_mono
      intro r hr
      have eq := (ok r hr).2
      have le := (ih r hr hb).2 (by simp [hp])
      rw [eq hp] at le
      unfold branch
      linarith
    · intro hp
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_mono
      intro r hr
      have hc := (ok r hr).1
      obtain ⟨q,_,eq,minimal⟩ := optimal_endpoint hv ha' hb hr
      have le := (ih r hr hb).1 (by simp [hp])
      have m : (v b q:ℝ) ≤ v b (choose r hr) := Nat.cast_le.mpr (minimal _ hc)
      rw [eq] at m
      unfold branch
      linarith
  | @mix p a b x y t ht hu left right ih jh =>
    constructor
    · intro hp
      have l := mul_le_mul_of_nonneg_left ((ih ha).1 hp) ht
      have r := mul_le_mul_of_nonneg_left ((jh ha).1 hp) (sub_nonneg.mpr hu)
      linarith
    · intro hp
      have l := mul_le_mul_of_nonneg_left ((ih ha).2 hp) ht
      have r := mul_le_mul_of_nonneg_left ((jh ha).2 hp) (sub_nonneg.mpr hu)
      linarith

theorem attainable {v : Values} (hv : Valid v) (p : Bool) (a b : Side)
    (ha : live a) (hb : legal b) : Play v p a b (v a b) := by
  suffices ∀ n : Nat, ∀ p x y, live x → legal y → pips x+pips y < n →
      Play v p x y (v x y) from this _ p a b ha hb (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u x y hx hy lt
    rcases zero_or_live y hy with rfl|ly
    · rw [hv.1 x hx,Nat.cast_zero]
      exact .done _ _
    rw [← roll_mean hv hx ly]
    let pick (r : Roll) (h : r ∈ rolls) := Classical.choose (optimal_endpoint hv hx ly h)
    refine Play.move hx ly _ pick ?_ ?_
    · intro r hr
      have h := Classical.choose_spec (optimal_endpoint hv hx ly hr)
      exact ⟨h.1, fun _ => h.2.1⟩
    intro r hr
    obtain ⟨hc,eq,_⟩ := Classical.choose_spec (optimal_endpoint hv hx ly hr)
    change v y (pick r hr) = _ at eq
    obtain ⟨validChild,drop⟩ := ends_progress hx hr hc
    change pips (pick r hr) < pips x at drop
    unfold branch
    rw [sub_sub_cancel,← eq]
    exact ih _ _ _ ly validChild (by omega)

#print axioms security
#print axioms attainable
end DoubleSix.Bear
