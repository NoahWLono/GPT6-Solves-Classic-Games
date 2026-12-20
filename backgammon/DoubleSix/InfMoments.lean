import DoubleSix.InfGame
import DoubleSix.RateShape

/-! Algebraic post-Crawford base and algebraic attained maxima
for the exponential one-game tests. -/
namespace DoubleSix.Inf
noncomputable section
open DoubleSix.Full DoubleSix.Boundary DoubleSix.Series DoubleSix.Exponential
open Filter

namespace Shift
variable (p : Shift) (t A L : ℝ)

theorem post : Moves p (Boundary.terms (fun j => t^j))
    (fun i => Boundary.terms (fun j => (p.atStep t i)^j)) := by
  constructor
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro _ _; exact (p.itself t).pow 1
  intro j c l
  cases j
  · exact (p.itself t).pow _
  exact p.zero

theorem root (rt : Root H t) :
    ∀ᶠ i in hyperfilter ℕ, Root H (p.atStep t i) := by
  have one := p.one.le (p.itself t) rt.1
  have change : p.Shows (price H t) (fun i => price H (p.atStep t i)) :=
    (p.post t).opening
  rw [rt.2] at change
  filter_upwards [one,change.eq p.one] with i lo hi
  exact ⟨lo,hi⟩

theorem menus (h : ℕ) :
    Moves p (book h A L) (fun i => book h (p.atStep A i) (p.atStep L i)) := by
  constructor
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro j c; cases j
    · exact (p.itself A).pow _
    exact (p.itself L).pow _
  intro j c l
  cases j
  · exact (p.itself A).pow _
  exact (p.itself L).pow _

theorem approved (ok : Test A L) :
    ∀ᶠ i in hyperfilter ℕ, Test (p.atStep A i) (p.atStep L i) := by
  obtain ⟨h,w⟩ := ok.proof
  have e : p.Shows (J h A L) (fun i => J h (p.atStep A i) (p.atStep L i)) :=
    (p.menus A L h).opening
  filter_upwards [p.one.lt (p.itself A) ok.gain,p.zero.lt (p.itself L) ok.loss,
    (p.itself L).le p.one ok.small,e.le p.one w] with i one pos small pass
  exact ⟨one,pos,small,h,pass⟩

end Shift

theorem post_algebraic {t : ℝ} (rt : Root H t) : IsAlgebraic ℚ t := by
  by_contra free
  obtain ⟨p,inc⟩ := Shift.improved free
  obtain ⟨i,lt,rt'⟩ := (inc.and (p.root t rt)).exists
  exact lt.ne (law.unique rt rt')

theorem best_algebraic {A L : ℝ} (n m : ℕ) (ok : Test A L)
    (best : ∀ a b : ℝ, Test a b → a^n*b^m ≤ A^n*L^m) :
    IsAlgebraic ℚ (A^n*L^m) := by
  by_contra free
  obtain ⟨p,inc⟩ := Shift.improved free
  have eq := (p.itself _).eq (((p.itself A).pow n).mul ((p.itself L).pow m))
  obtain ⟨i,pass,lt,ident⟩ := ((p.approved A L ok).and (inc.and eq)).exists
  exact (not_lt_of_ge (best _ _ pass)) (lt.trans_eq ident)

#print axioms post_algebraic
#print axioms best_algebraic
end
end DoubleSix.Inf
