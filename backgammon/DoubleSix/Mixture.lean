import DoubleSix.Hedge
import DoubleSix.ScoreFloor

/-! A small score certificate can use the same take fraction at all
hypothetical leader offers during one game. It is enough that the better
pure reply pays at least the convex combination. -/
namespace DoubleSix.Contest
open DoubleSix.Coordinate

variable {k n m : ℕ} {s x y a b : ℝ}

theorem mixture_step (hk : 0 < k) (hn : 1 < n) (hm : 1 < m) (hs : 0 < s)
    (xy : y ≤ x) (ha : 0 ≤ a) (hb : 0 < b) (ab : a ≤ b) (live : 0 < a ∨ x=y)
    (center : ∀ f : ℕ, 1 ≤ f → f ≤ 3 →
      x ≤ s * F k (n-f) m ∧ y ≤ s * F k n (m-f))
    (paid : ∀ f : ℕ, 1 ≤ f → f ≤ 3 →
      b*x ≤ (b-a)*(s*F k n (m-1)) + a*(s*F k (n-2*f) m) ∧
      b*y ≤ (b-a)*(s*F k n (m-1)) + a*(s*F k n (m-2*f))) :
    (x+y)/2 ≤ s*F k n m := by
  let D := s*F k n (m-1)
  let u : Coordinate.Units := ⟨x-y,y,sub_nonneg.mpr xy⟩
  let w : Coordinate.Units :=
    ⟨b*(x-y)/a,(b*y-(b-a)*D)/a,
      div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr xy)) ha⟩
  have one : u.eval 1 = x := by simp [u,Units.eval]
  have zero : u.eval 0 = y := by simp [u,Units.eval]
  have eq : ∀ z, b*u.eval z = (b-a)*D + a*w.eval z ∨ (a=0 ∧ u.eval z ≤ D) := by
    intro z
    by_cases p : a=0
    · have g := (paid 1 Nat.one_pos (by decide)).1
      rw [p,zero_mul,add_zero,sub_zero] at g
      have l := le_of_mul_le_mul_left g hb
      have e : x=y := live.resolve_left (by rw [p]; exact lt_irrefl _)
      right
      refine ⟨p,?_⟩
      have r : u.eval z = x := by simp [u,Units.eval,e]
      rwa [r]
    left
    simp only [w,u,Units.eval]
    field_simp
    ring
  have basic : Shield k n m s 1 u := by
    intro f lo hi
    rw [one,zero,one_mul]
    exact center f lo hi
  have higher : Shield k n m s 2 w := by
    intro f lo hi
    by_cases p : a=0
    · have pos (n m) := mul_nonneg hs.le (baseline hk n m).1
      simpa only [w,Units.eval,p,div_zero,zero_mul,add_zero] using
        And.intro (pos (n-2*f) m) (pos n (m-2*f))
    have pa := lt_of_le_of_ne ha (Ne.symm p)
    have apply_eq (z : ℝ) := (eq z).resolve_right (fun h => p h.1)
    have win := apply_eq 1
    have lose := apply_eq 0
    rw [one] at win
    rw [zero] at lose
    have q := paid f lo hi
    change b*x ≤ (b-a)*D + _ ∧ b*y ≤ (b-a)*D + _ at q
    rw [win,lose] at q
    exact ⟨le_of_mul_le_mul_left (le_of_add_le_add_left q.1) pa,
           le_of_mul_le_mul_left (le_of_add_le_add_left q.2) pa⟩
  have bound (z) : u.eval z ≤ max D (w.eval z) := by
    rcases eq z with h|⟨_,q⟩
    · apply le_of_mul_le_mul_left _ hb
      rw [h]
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ (w.eval z)) (sub_nonneg.mpr ab))
        (mul_le_mul_of_nonneg_left (le_max_right D _) ha)) ?_
      rw [← add_mul,sub_add_cancel]
    exact q.trans (le_max_left _ _)
  have price := Shield.opening hn hm hs basic higher bound
  rw [show (x+y)/2 = u.eval (1/2) by simp only [u,Units.eval]; ring]
  exact price

#print axioms mixture_step
end DoubleSix.Contest
