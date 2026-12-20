import DoubleSix.StakeRights
import DoubleSix.StakeGate

/-! Two simultaneous comparison statements. One covers paired ownership
rights. The other follows the copies at possibly unequal stakes with both
cubes held by the minimizing player. -/
namespace DoubleSix.Stakes
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Boundary
open DoubleSix.Contest DoubleSix.Coordinate DoubleSix.Transport

variable {k n m s r : ℕ} {c d : Capped k} {x y z t : ℝ} {u : Vect k}

structure Invariant (n m : ℕ) (u : Vect k) : Prop where
  still : ∀ {s r c d x y z}, st c = s → st d = r → held c true → held d true →
    Range (wins k n m) (losses k n m) s r x y z → Both u c d x y z
  live : ∀ {s c d x y z}, Along s c d x y →
    Plan (wins k n m) (losses k n m) s x y z → Both u c d x y z

theorem initial (n m k : ℕ) : Invariant n m (fun _ : State (Capped k) => (-1:ℝ)) := by
  constructor
  · intro s r c d x y z _ _ _ _ p b t
    simpa [chance] using p.bound
  intro s c d x y z _ p b t
  simpa [chance] using p.here.bound

section
variable (hn : 1 < n) (hm : 1 < m) (inv : Invariant n m u)
include hn hm inv

theorem Invariant.closed (sc : st c = s) (sd : st d = r) (a : held c true) (b : held d true)
    (p : Range (wins k n m) (losses k n m) s r x y z) : Both (advance n m u) c d x y z := by
  intro i j
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (frozen _ _ _ i j _ a) p.left)
    (mul_le_mul_of_nonneg_left (frozen _ _ _ i (!j) _ b) p.right))
    (p.rolled hn hm sc sd (inv.still sc sd a b p) i j)

theorem Invariant.last (link : Along s c d x y)
    (plan : Plan (wins k n m) (losses k n m) s x y z)
    (b : Position) (off : liveCube n m false d) (large : 1 < s) (share : t ≤ y)
    (next : Range (wins k n m) (losses k n m) s (2*s) x t (z-(y-t)*wins k n m s)) :
    x*probability.eval (advance n m u (b,true,c)) +
      y*probability.eval (advance n m u (b,false,d)) ≤ z := by
  have old := plan.here
  have direct := old.rolled hn hm link.left link.right (inv.live link plan) b true
  obtain ⟨size,own⟩ := taken off
  have sd := size.trans (congrArg (2*·) link.right)
  have roll := next.rolled hn hm link.left sd
    (inv.still link.left sd (link.holder large) own next) b true
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (leave _ _ _ b _) old.left) _) ?_
  rw [max_formula hn hm u b off link.right]
  apply roll_offer direct
  exact average_response next.right share roll ⟨min_le_left _ _,min_le_right _ _⟩

theorem Invariant.matching (link : Along s c d x y)
    (plan : Plan (wins k n m) (losses k n m) s x y z)
    (b : Position) (off : liveCube n m false d) (offer : liveCube n m true c)
    (share : t ≤ y)
    (next : Plan (wins k n m) (losses k n m) (2*s) t x (z-(y-t)*wins k n m s)) :
    x*probability.eval (advance n m u (b,true,c)) +
      y*probability.eval (advance n m u (b,false,d)) ≤ z := by
  have old := plan.here
  have direct := old.rolled hn hm link.left link.right (inv.live link plan) b true
  have paired := link.paid (t:=t) (v:=x) offer off
  have roll := next.here.rolled hn hm paired.left paired.right (inv.live paired next) b false
  rw [max_formula hn hm u b off link.right,min_formula hn hm u b offer link.left]
  apply both_offer old.left old.right direct
  · simpa only [mul_one] using (old.points 1 le_rfl (by decide)).2
  rw [add_comm] at roll
  exact average_response next.here.left share roll ⟨min_le_left _ _,min_le_right _ _⟩

theorem Invariant.mixed {i j h v : ℝ} (link : Along s c d x y)
    (plan : Plan (wins k n m) (losses k n m) s x y z)
    (b : Position) (off : liveCube n m false d) (offer : liveCube n m true c)
    (large : 1 < s)
    (one : Range (wins k n m) (losses k n m) s (2*s) (x-j) (y-i) h)
    (more : Plan (wins k n m) (losses k n m) (2*s) i j v)
    (sum : h+v ≤ z) :
    x*probability.eval (advance n m u (b,true,c)) +
      y*probability.eval (advance n m u (b,false,d)) ≤ z := by
  have old := plan.here
  have direct := old.rolled hn hm link.left link.right (inv.live link plan) b true
  have paired := link.paid (t:=i) (v:=j) offer off
  have go := more.here.rolled hn hm paired.left paired.right (inv.live paired more) b false
  have own := (taken off).2
  have stay := one.rolled hn hm link.left paired.left
    (inv.still link.left paired.left (link.holder large) own one) b true
  rw [max_formula hn hm u b off link.right,min_formula hn hm u b offer link.left]
  exact blend_offer old.left old.right more.here.right one.left direct
    (by simpa only [mul_one] using (old.points 1 le_rfl (by decide)).2) stay go sum

theorem Invariant.onturn (link : Along s c d x y)
    (plan : Plan (wins k n m) (losses k n m) s x y z) (b : Position) :
    x*probability.eval (advance n m u (b,true,c)) +
      y*probability.eval (advance n m u (b,false,d)) ≤ z := by
  by_cases off : liveCube n m false d
  · have full := plan
    cases plan with
    | stop large _ share next => exact inv.last hn hm link full b off large share next
    | blend large _ dead one more sum =>
      by_cases ld : s < m
      · exact inv.mixed hn hm link full b off (link.both hn hm ld off) large one more sum
      apply inv.last hn hm link full b off large (le_refl y)
      rw [sub_self,zero_mul,sub_zero]
      exact dead.sufficient hn (by omega)
    | rise _ share dead next =>
      by_cases ld : s < m
      · exact inv.matching hn hm link full b off (link.both hn hm ld off) share next
      have large : 1 < s := by omega
      apply inv.last hn hm link full b off large (le_refl y)
      rw [sub_self,zero_mul,sub_zero]
      exact (dead large).sufficient hn (by omega)
  rw [fixed _ _ u b _ _ off]
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (leave _ _ _ b _) plan.here.left) _)
    (plan.here.rolled hn hm link.left link.right (inv.live link plan) b true)

theorem Invariant.step : Invariant n m (advance n m u) := by
  constructor
  · intro s r c d x y z sc sd a b p
    exact inv.closed hn hm sc sd a b p
  intro s c d x y z link plan b t
  cases t
  · have g := inv.onturn hn hm link plan b
    rcases link.kind with ⟨rfl,rfl,_,rfl⟩|⟨a,_⟩
    · rw [add_comm] at g
      exact g
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (frozen _ _ _ b false _ a) plan.here.left)
      (mul_le_mul_of_nonneg_left (leave _ _ _ b _) plan.here.right))
      (plan.here.rolled hn hm link.left link.right (inv.live link plan) b false)
  exact inv.onturn hn hm link plan b

end

#print axioms Invariant.step
end DoubleSix.Stakes
