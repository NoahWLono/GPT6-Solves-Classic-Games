import Std

/-! Summarize a set of distinct legal post-roll outcomes by a winner
and the most competitive different outcome. H includes the ID tiebreak.
The hypotheses on H and L can also incorporate die-use penalties. -/
namespace DoubleSix.Rival

variable {α : Type} {A B C D : α → Prop} {H L : α → Nat}

def Wins (H : α → Nat) (A : α → Prop) (x : α) := ∀ y, A y → H x ≤ H y

structure Keeps (H L : α → Nat) (A B : α → Prop) : Prop where
  subset : ∀ x, B x → A x
  top : ∀ y, A y → ∃ z, B z ∧ H z ≤ H y
  others : ∀ x, Wins H B x → ∀ y, A y → y ≠ x → ∃ z, B z ∧ z ≠ x ∧ L z ≤ L y

theorem lift_win (s : Keeps H L A B) {x : α} (w : Wins H B x) : Wins H A x := by
  intro y hy
  obtain ⟨z,h,r⟩ := s.top y hy
  exact Nat.le_trans (w z h) r

theorem pair {i r : α} (hi : A i) (hr : A r) (wi : Wins H A i)
    (tie : H i < H r) (wr : ∀ y, A y → y ≠ i → L r ≤ L y) :
    Keeps H L A (fun z => z = i ∨ z = r) := by
  constructor
  · rintro _ (rfl|rfl) <;> assumption
  · exact fun y hy => ⟨i,.inl rfl,wi y hy⟩
  · intro x wx y hy diff
    by_cases same : y = i
    · exact ⟨y,.inl same,diff,Nat.le_refl _⟩
    have other : r ≠ x := by
      rintro rfl
      exact Nat.not_le_of_gt tie (wx i (.inl rfl))
    exact ⟨r,.inr rfl,other,wr _ hy same⟩

theorem combine (s : Keeps H L A B) (t : Keeps H L C D) :
    Keeps H L (fun z => A z ∨ C z) (fun z => B z ∨ D z) := by
  constructor
  · rintro x (h|h)
    · exact .inl (s.subset _ h)
    · exact .inr (t.subset _ h)
  · rintro y (h|h)
    · obtain ⟨z,m,a⟩ := s.top _ h
      exact ⟨z,.inl m,a⟩
    · obtain ⟨z,m,a⟩ := t.top _ h
      exact ⟨z,.inr m,a⟩
  · rintro x w y (h|h) diff
    · obtain ⟨z,m,a⟩ := s.others x (fun i g => w i (.inl g)) y h diff
      exact ⟨z,.inl m,a⟩
    · obtain ⟨z,m,a⟩ := t.others x (fun i g => w i (.inr g)) y h diff
      exact ⟨z,.inr m,a⟩

theorem compose (s : Keeps H L A B) (t : Keeps H L B C) : Keeps H L A C := by
  constructor
  · exact fun z h => s.subset z (t.subset z h)
  · intro y hy
    obtain ⟨i,m,h⟩ := s.top y hy
    obtain ⟨j,n,u⟩ := t.top i m
    exact ⟨j,n,Nat.le_trans u h⟩
  · intro x w y hy d
    obtain ⟨i,m,ne,h⟩ := s.others x (lift_win t w) y hy d
    obtain ⟨j,n,neq,u⟩ := t.others x w i m ne
    exact ⟨j,n,neq,Nat.le_trans u h⟩

theorem separation (s : Keeps H L A B) {x : α} (w : Wins H B x) (u : Nat) :
    (∀ z, B z → z ≠ x → u ≤ L z) ↔ ∀ z, A z → z ≠ x → u ≤ L z := by
  constructor
  · intro h y hy d
    obtain ⟨z,t,ne,a⟩ := s.others x w y hy d
    exact Nat.le_trans (h z t ne) a
  · exact fun h y hy => h y (s.subset y hy)

theorem inherited {V U R : α → Nat} {x y : α} (hx : A x) (hy : A y)
    (lo : ∀ z, A z → L z ≤ V z) (hi : ∀ z, A z → V z ≤ R z)
    (inside : R x ≤ U x) (sep : ∀ z, A z → z ≠ x → U x ≤ L z)
    (refined : Wins R A y) (ties : R y = R x → y = x) : y = x ∧ Wins V A y := by
  have eq : y = x := by
    by_cases diff : y = x
    · exact diff
    have a := hi y hy
    have b := refined x hx
    have c := lo y hy
    have d := sep y hy diff
    exact ties (by omega)
  subst y
  refine ⟨rfl,?_⟩
  intro z hz
  by_cases e : z = x
  · subst z; exact Nat.le_refl _
  have a := hi x hx
  have b := sep z hz e
  have c := lo z hz
  omega

/-- Choosing by refined upper endpoint alone can abandon the certified
action on a tie. The first alternative is worth 1, the second 2. -/
theorem counterexample :
    ∃ L V R U : Bool → Nat,
      (∀ x, L x ≤ V x ∧ V x ≤ R x ∧ R x ≤ U x) ∧
      U false ≤ L true ∧ U false < U true ∧
      Wins R (fun _ => True) true ∧ ¬ Wins V (fun _ => True) true := by
  refine ⟨(fun x => if x then 2 else 0),(fun x => if x then 2 else 1),
    (fun _ => 2),(fun x => if x then 3 else 2),?_,by decide,by decide,?_,?_⟩
  · intro x; cases x <;> decide
  · intro x _; exact Nat.le_refl _
  · exact fun h => (by decide : ¬ 2 ≤ 1) (h false trivial)

#print axioms counterexample
#print axioms compose
#print axioms separation
#print axioms inherited
end DoubleSix.Rival
