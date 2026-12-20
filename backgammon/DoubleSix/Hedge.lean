import DoubleSix.Insurance

/-! Lower bounds that remember whether the cube was turned. For each
stake compare with a game that pays one on a win and zero on a loss.
The lower side never needs to offer in the actual game. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m : ℕ} {u w : Coordinate.Units} {s : ℝ}

def Shield (k n m : ℕ) (s : ℝ) (c : ℕ) (u : Coordinate.Units) : Prop :=
  ∀ f : ℕ, 1 ≤ f → f ≤ 3 →
    u.eval 1 ≤ s * F k (n-c*f) m ∧ u.eval 0 ≤ s * F k n (m-c*f)

def Pairing (k : ℕ) (u w v : Coordinate.Units) (_ : Capped 1) (d : Capped k) : Prop :=
  (v=u ∧ d=none) ∨ (v=w ∧ Owned 2 d)

theorem Shield.opening (hn : 1 < n) (hm : 1 < m) (hs : 0 < s)
    (initial : Shield k n m s 1 u) (taken : Shield k n m s 2 w)
    (choose : ∀ z, u.eval z ≤ max (s*F k n (m-1)) (w.eval z)) :
    u.eval (1/2) ≤ s * F k n m := by
  let r := terms (fun _ => 1)
  let v := mult s hs.le
  have cmp : Duplex r (stage k n m) (Pairing k u w) v := by
    constructor
    · intro x
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d cd p l
        change x.eval (if p then 0 else 1) ≤ (mult s hs.le).eval
          (prizes k n m p (Cube.stake (decode d) * Cube.factor l false (decode d)))
        rw [multiple,award_points]
        let f := Cube.factor l false Cube.center
        have e : Shield k n m s (Cube.stake (decode d)) x := by
          rcases cd with ⟨rfl,rfl⟩|⟨rfl,h,_⟩
          · exact initial
          · rw [h]; exact taken
        have pf : 1 ≤ f ∧ f ≤ 3 := terminal l
        have pos : 0 < Cube.stake (decode d)*f := by
          rcases cd with ⟨_,rfl⟩|⟨_,h,_⟩
          · change 0 < 1*f; omega
          · rw [h]; omega
        cases p
        · rw [gains k hn hm pos]
          exact (e f pf.1 pf.2).1
        rw [loses k hn hm pos]
        exact (e f pf.1 pf.2).2
      · intro c d cd _
        exact Or.inl cd
    intro x c d cd opt
    have rise := new_owner opt
    have owned := old_owner opt
    rcases cd with ⟨rfl,rfl⟩|⟨_,_,a⟩
    · refine ⟨w,Or.inr ⟨rfl,rise⟩,?_⟩
      intro z
      change x.eval z ≤ max ((mult s hs.le).eval (prizes k n m true 1)) (w.eval z)
      rw [multiple,loses k hn hm Nat.one_pos]
      exact choose z
    exact False.elim (owned a)
  let y := max (u.eval 0) (w.eval 0)
  let j := 2*y/s - 1
  have init : v.eval j = y := by
    unfold v j
    rw [multiple,chance]
    have := hs.ne'
    field_simp
    ring
  have start : ∀ {x c d}, Pairing k u w x c d → x.eval 0 ≤ v.eval j := by
    intro x c d cd
    rw [init]
    rcases cd with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; exact le_max_left _ _
    rw [e]; exact le_max_right _ _
  have h := cmp.opening (u:=u) start (Or.inl ⟨rfl,rfl⟩)
  change u.eval (H (fun _ => 1)) ≤ (mult s hs.le).eval (openingValue (stage k n m)) at h
  rw [law.fair,multiple,price k (by omega : 0 < n) (by omega : 0 < m)] at h
  exact h

#print axioms Shield.opening
end DoubleSix.Contest
