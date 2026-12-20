import DoubleSix.ScoreCeiling

/-! Standard match lower comparison. The post-Crawford trailer can
continue simulating its checker strategy after an extra offer. In the
four-cube case the pass price supplies part of an affine barrier, so
the losing branch may be credited even when a large loss ends the match. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m : ℕ} {q : Reward} {u w : Coordinate.Units} {r : ℝ}

noncomputable def mult (r : ℝ) (p : 0 ≤ r) : Coordinate.Units :=
  ⟨r*(1/2),r*(1/2),mul_nonneg p (by norm_num)⟩

theorem multiple (p : 0 ≤ r) (x : ℝ) :
    (mult r p).eval x = r * probability.eval x := by
  rw [chance]
  simp only [mult,Coordinate.Units.eval]
  ring

structure Funding (k n m : ℕ) (q : Reward) (u w : Coordinate.Units) (r : ℝ) : Prop where
  pos : 0 < r
  gain : ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ 6 → u.eval (q i) ≤ r * F k (n-j) m
  loss : ∀ j : ℕ, 0 < j → j ≤ 6 → u.eval 0 ≤ r * F k n (m-j)
  gain4 : ∀ f : ℕ, 1 ≤ f → f ≤ 3 → w.eval (q (2*f)) ≤ r * F k (n-4*f) m
  loss4 : ∀ f : ℕ, 1 ≤ f → f ≤ 3 → w.eval 0 ≤ r * F k n (m-4*f)
  mix : ∀ z : ℝ, u.eval z ≤ max (r * F k n (m-2)) (w.eval z)

def Owned (s : ℕ) (d : Capped k) : Prop :=
  Cube.stake (decode d) = s ∧ (decode d).owner = some false

def Track (hk : 0 < k) (u w x : Coordinate.Units) (c : Capped 1) (d : Capped k) : Prop :=
  (x=u ∧ (Link hk c d ∨ Owned 2 d)) ∨ (x=w ∧ c=paid ∧ Owned 4 d)

theorem terminal (l : Side) : 1 ≤ Cube.factor l false Cube.center ∧
    Cube.factor l false Cube.center ≤ 3 := by
  unfold Cube.factor
  split_ifs <;> decide

theorem new_owner {d : Capped k} (h : (stage k n m).canOffer true d = true) :
    Owned (2*Cube.stake (decode d)) ((stage k n m).accepted true d) := by
  have pos := ((match_offer _ _ _ _).mp h).2.1 k rfl
  change Owned _ (accept true d)
  rw [Owned,accept_spec _ _ pos]
  exact (Cube.take_valid _ _).2

theorem old_owner {d : Capped k} (h : (stage k n m).canOffer true d = true) :
    (decode d).owner ≠ some false := by
  have own := ((match_offer _ _ _ _).mp h).1
  rcases own with h|h <;> rw [h] <;> decide

theorem Funding.terminal_le (hk : 0 < k) (hn : 1 < n) (hm : 1 < m)
    (fund : Funding k n m q u w r)
    {x c d} (rel : Track hk u w x c d) (p : Bool) (l : Side) :
    x.eval ((terms q).win p c l) ≤ (mult r fund.pos.le).eval ((stage k n m).win p d l) := by
  rw [multiple]
  change _ ≤ r * probability.eval (prizes k n m p
    (Cube.stake (decode d) * Cube.factor l false (decode d)))
  rw [award_points]
  let f := Cube.factor l false Cube.center
  obtain ⟨lo,hi⟩ : 1 ≤ f ∧ f ≤ 3 := terminal l
  rcases rel with ⟨rfl,small⟩ | ⟨rfl,rfl,eq,_⟩
  · let j := Cube.stake (decode d)*f
    have i : points c l ≤ j ∧ j ≤ 6 := by
      rcases small with same|⟨eq,_⟩
      · have e : j = points c l := (award_points l d).symm.trans (sale same l)
        rw [e]
        exact ⟨le_rfl,(pts c l).2⟩
      unfold j
      rw [eq]
      change stake c * f ≤ 2 * f ∧ 2 * f ≤ 6
      unfold stake
      split <;> omega
    have h := (pts c l).1
    have z := lt_of_lt_of_le h i.1
    cases p
    · rw [gains k hn hm z]
      exact fund.gain _ _ h i.1 i.2
    rw [loses k hn hm z]
    exact fund.loss _ z i.2
  rw [eq]
  cases p
  · rw [gains k hn hm (show 0 < 4 * f by omega)]
    exact fund.gain4 f lo hi
  rw [loses k hn hm (show 0 < 4 * f by omega)]
  exact fund.loss4 f lo hi

theorem Funding.compare (hk : 0 < k) (hn : 1 < n) (hm : 1 < m)
    (fund : Funding k n m q u w r) :
    Duplex (terms q) (stage k n m) (Track hk u w) (mult r fund.pos.le) := by
  constructor
  · intro x
    constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d cd p l
      exact fund.terminal_le hk hn hm cd p l
    · intro c d cd opt
      have e : c=none := by simpa [quiet,terms] using opt
      subst c
      rcases cd with ⟨rfl,small⟩|⟨_,eq,_⟩
      · rcases small with (⟨_,rfl⟩|⟨eq,_⟩)|raised
        · refine Or.inr ⟨ready hk hn hm,?_,Or.inl ⟨rfl,Or.inl (Or.inr ⟨rfl,rise hk n m⟩)⟩⟩
          change x.eval (q 1) ≤ (mult r _).eval (prizes k n m false 1)
          rw [multiple,gains k hn hm Nat.one_pos]
          exact fund.gain 1 1 Nat.one_pos le_rfl (by decide)
        · cases eq
        exact Or.inl (Or.inl ⟨rfl,Or.inr raised⟩)
      cases eq
  intro x c d cd opt
  have rise' := new_owner opt
  have owned := old_owner opt
  rcases cd with ⟨rfl,h⟩|⟨_,_,_,a⟩
  · rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨_,a⟩
    · exact ⟨x,Or.inl ⟨rfl,Or.inr rise'⟩,fun z => le_max_right _ _⟩
    · refine ⟨w,Or.inr ⟨rfl,rfl,rise'⟩,?_⟩
      intro z
      change x.eval z ≤ max ((mult r _).eval (prizes k n m true 2)) (w.eval z)
      rw [multiple,loses k hn hm (by decide : 0 < 2)]
      exact fund.mix _
    exact False.elim (owned a)
  exact False.elim (owned a)

theorem Funding.opening (hk : 0 < k) (hn : 1 < n) (hm : 1 < m)
    (fund : Funding k n m q u w r) :
    u.eval (H q) ≤ r * F k n m := by
  let y := max (u.eval 0) (w.eval 0)
  let j := 2*y/r - 1
  have init : (mult r fund.pos.le).eval j = y := by
    rw [multiple,chance]
    unfold j
    have h := fund.pos.ne'
    field_simp
    ring
  have first : ∀ {x c d}, Track hk u w x c d → x.eval 0 ≤ (mult r fund.pos.le).eval j := by
    intro x c d rel
    rw [init]
    rcases rel with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cmp := (fund.compare hk hn hm).opening (u:=u) first (Or.inl ⟨rfl,Or.inl center⟩)
  rw [multiple,price k (by omega : 0 < n) (by omega : 0 < m)] at cmp
  exact cmp

#print axioms Funding.opening
end DoubleSix.Contest
