import DoubleSix.Personal
import DoubleSix.Twin

/-! Equating stake-normalized games on a closed subset of cube contexts. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Coordinate DoubleSix.Unlimited
noncomputable section

variable {X Y : Type} {r : Terms X} {t : Terms Y} {R : X → Y → Prop} {u v : Units}

structure Mirror (r : Terms X) (t : Terms Y) (R : X → Y → Prop) (u v : Units) : Prop where
  win : ∀ {c d}, R c d → ∀ p l, u.eval (r.win p c l) = v.eval (t.win p d l)
  offer : ∀ {c d}, R c d → ∀ p, (r.canOffer p c = true ↔ t.canOffer p d = true)
  next : ∀ {c d}, R c d → ∀ p, r.canOffer p c = true →
    u.eval (r.pass p c) = v.eval (t.pass p d) ∧ R (r.accepted p c) (t.accepted p d)

theorem Mirror.swap (h : Mirror r t R u v) : Mirror t r (fun y x => R x y) v u := by
  refine ⟨fun a p l => (h.win a p l).symm,fun a p => (h.offer a p).symm,?_⟩
  intro d c a p m
  obtain ⟨q,z⟩ := h.next a p ((h.offer a p).mpr m)
  exact ⟨q.symm,z⟩

theorem Mirror.compare (h : Mirror r t R u v) : Twin r t R u v := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · exact fun a p l => (h.win a p l).le
    intro c d a m
    obtain ⟨q,z⟩ := h.next a false m
    exact Or.inr ⟨(h.offer a false).mp m,q.le,z⟩
  intro c d a m
  have b := (h.offer a true).mpr m
  obtain ⟨q,z⟩ := h.next a true b
  exact ⟨b,q.le,z⟩

theorem Mirror.values [Fintype X] [Fintype Y] (h : Mirror r t R u v)
    (eq : u.eval 0 = v.eval 0) {c d} (a : R c d) (b : Position) (p : Bool) :
    u.eval (value _ (game r) (b,p,c)) = v.eval (value _ (game t) (b,p,d)) :=
  le_antisymm (h.compare.values eq.le a b p) (h.swap.compare.values eq.ge a b p)

variable {k n : ℕ} {p q i : Bool}

-- The player owning the cube after r further takes.
def last (i : Bool) : ℕ → Bool
| 0 => i
| r+1 => last (!i) r

theorem opposite (i : Bool) (r : ℕ) : last (!i) r = !(last i r) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => exact ih (!i)

theorem pair (i : Bool) (r : ℕ) : last i (r+2) = last i r := by
  simp [last]

theorem even (i : Bool) (r : ℕ) : last i (2*r) = i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.mul_succ,pair,ih]

theorem odd (i : Bool) (r : ℕ) : last i (2*r+1) = (!i) := even (!i) r

def chips (c : Capped k) : ℝ := (Cube.stake (decode c) : ℝ)
theorem positive (c : Capped k) : 0 < chips c := by unfold chips Cube.stake; positivity
def num (c : Capped k) : Units := ⟨(chips c)⁻¹,0,(inv_pos.mpr (positive c)).le⟩

theorem quote (c : Capped k) (x : ℝ) : (num c).eval x = x / chips c := by
  simp [num,Units.eval,div_eq_inv_mul]

theorem increase {c : Capped k} (a : (decode c).exponent < k) (p : Bool) :
    chips (accept p c) = chips c * 2 := by
  rw [chips,accept_spec _ _ a,(Cube.take_valid _ _).2.1,chips]
  push_cast
  ring

def Align (q : Bool) (x : Capped k) (y : Personal.Levels (n+1))
    (c : Capped k) (d : Personal.Levels (n+1)) :=
  chips c / chips x = chips d / chips y ∧
  ∃ i r, (decode c).owner = some i ∧ (decode d).owner = some i ∧
    (decode c).exponent+r=k ∧ (decode d).exponent+r=n+1 ∧ last i r=q

variable {x c : Capped k} {y d : Personal.Levels (n+1)}

theorem Align.ident (a : Align q x y c d) : Personal.owner q d = (decode c).owner := by
  obtain ⟨_,i,r,u,v,_,h,_⟩ := a
  have m : Personal.e d < n+1+1 := by unfold Personal.e;omega
  rw [Personal.owner,if_pos m,v,u]

theorem Align.offer (a : Align q x y c d) (p : Bool) :
    eligible p c = true ↔ Personal.permit q p d = true := by
  have o := a.ident
  obtain ⟨_,i,r,u,v,g,h,z⟩ := a
  simp only [eligible,Personal.permit,Personal.e,decide_eq_true_eq,o,u,
    Option.some.injEq,not_false_eq_true,reduceCtorEq,false_or]
  cases r with
  | zero =>
    change i = q at z
    simp only [Nat.add_zero] at g h
    rw [g,h,z]
    simp; exact Eq.symm
  | succ r =>
    have m : (decode c).exponent < k := by omega
    have l : (decode d).exponent < n+1 := by omega
    simp [m,l]

theorem Align.next (a : Align q x y c d) (ok : eligible p c = true) :
    Align q x y (accept p c) (accept p d) := by
  obtain ⟨m,i,r,u,v,g,h,z⟩ := a
  simp [eligible,u] at ok
  have l : (decode d).exponent < n+1+1 := by omega
  refine ⟨?_,?_⟩
  · rw [increase ok.1,increase l,mul_div_right_comm,mul_div_right_comm (chips d),m]
  rw [accept_spec _ _ ok.1,accept_spec _ _ l]
  cases r with
  | zero => omega
  | succ r =>
    refine ⟨!p,r,rfl,rfl,?_,?_,?_⟩
    · change (decode c).exponent+1+r=k
      omega
    · change (decode d).exponent+1+r=n+1
      omega
    rw [← ok.2]
    exact z

end
end DoubleSix.CapParity
