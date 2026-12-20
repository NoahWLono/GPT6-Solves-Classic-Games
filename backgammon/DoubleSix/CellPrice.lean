import DoubleSix.CellGame
import DoubleSix.ExpContinuous

/-! For a fixed test, the successful exponential bases are
covered by finitely many classes. The midpoint of two successful
pairs in a common class is also successful. -/
namespace DoubleSix.Cell
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Boundary DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Exponential
noncomputable section

def permission (h : ℕ) (p : Bool) (s : ℕ) :=
  decide (s < 2^(if p then h else h+1))

def gamePrice (h : ℕ) (u : Prize) := openingValue (layer (h+2) false (permission h) u)

theorem ordered (h : ℕ) (u v : Prize) (le : ∀ p j, u p j ≤ v p j) :
    gamePrice h u ≤ gamePrice h v := by
  have rel := more (A:=1) (B:=1) (L:=1) (M:=1) (le_refl h)
  have track : Tracks h (layer (h+2) false (permission h) u)
      (layer (h+2) false (permission h) v) (Bridge h) :=
    ⟨rel.start,fun cd => rel.same cd,fun cd => rel.bound cd,
      fun cd => rel.left cd,fun cd => rel.right cd⟩
  have cmp := track.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl
    (fun p j _ _ => unit.mono (le p j))
  rw [identity,identity] at cmp
  exact cmp

theorem mean_pow {x y : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) (j : ℕ) :
    ((x+y)/2)^j ≤ (x^j+y^j)/2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have ge : 0 ≤ (x-y)*(x^j-y^j) := by
      rcases le_total y x with le|le
      · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (pow_le_pow_left₀ py le j))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
        (sub_nonpos.mpr (pow_le_pow_left₀ px le j))
    rw [pow_succ,pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (div_nonneg (add_nonneg px py) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    linarith only [ge]

abbrev Bases := ℝ × ℝ
def midpoint (u v : Bases) : Bases := ((u.1 + v.1)/2,(u.2 + v.2)/2)

theorem group (h : ℕ) :
    ∃ I : Type, Finite I ∧ ∃ tag : Bases → I, ∀ u v, tag u = tag v →
      Test u.1 u.2 → Test v.1 v.2 → J h u.1 u.2 ≤ 1 → J h v.1 v.2 ≤ 1 →
      Test (midpoint u v).1 (midpoint u v).2 := by
  obtain ⟨I,fin,t,ok⟩ := half_price (permission h) (h+2)
  refine ⟨I,fin,fun u => t (prize u.1 u.2),?_⟩
  rintro ⟨A,L⟩ ⟨B,M⟩ eq p q le ge
  change Test A L at p
  change Test B M at q
  change Test ((A+B)/2) ((L+M)/2)
  refine ⟨by linarith only [p.gain,q.gain],half_pos (add_pos p.loss q.loss),
    by linarith only [p.small,q.small],h,?_⟩
  have avg : gamePrice h (half (prize A L) (prize B M)) = (J h A L + J h B M)/2 :=
    ok _ _ eq
  have bound : gamePrice h (half (prize A L) (prize B M)) ≤ 1 := by
    change J h A L ≤ 1 at le
    change J h B M ≤ 1 at ge
    linarith only [avg,le,ge]
  refine (ordered h (prize ((A+B)/2) ((L+M)/2)) _ ?_).trans bound
  intro b j
  cases b
  · exact mean_pow (zero_le_one.trans p.gain.le) (zero_le_one.trans q.gain.le) j
  exact mean_pow p.loss.le q.loss.le j

#print axioms group
end
end DoubleSix.Cell
