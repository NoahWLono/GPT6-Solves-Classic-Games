import DoubleSix.LoneWord

/-! For both orders list the unique longest prefix, then compare
their dice priority. This is equivalent to the complete generator,
even on the turn where the final man comes off. -/
namespace DoubleSix.Lone
open DoubleSix.Rules
open DoubleSix.Last (board)
open DoubleSix.Bear (rolls)

def Die (d : Nat) := 1 ≤ d ∧ d ≤ 6
instance (d : Nat) : Decidable (Die d) := by unfold Die; infer_instance
theorem facesOf : ∀ r ∈ rolls, Die r.1 ∧ Die r.2 := by decide +kernel

variable {n x y d e : Nat}

theorem orders_two (d e : Nat) (ds : List Nat) :
    ds ∈ orders d e ↔ ds = word d e ∨ ds = word e d := by
  by_cases h : d=e
  · subst e; simp [orders,word]
  simp [orders,word,h,Ne.symm h]

theorem faces_word (pd : Die d) (pe : Die e) : faces (word d e) := by
  intro i mem
  by_cases h : d=e
  · simp [word,h] at mem
    exact mem.symm ▸ pe
  simp [word,h] at mem
  rcases mem with rfl|rfl <;> assumption

theorem two {r : Result} (n y : Nat) (up : x ≤ 25) (pd : Die d) (pe : Die e) :
    r ∈ moves (board n (x,y)) d e ↔
    (r=pack n (route x y d e) ∧ noWorse (route x y d e).path (route x y e d).path) ∨
    (r=pack n (route x y e d) ∧ noWorse (route x y e d).path (route x y d e).path) := by
  let a := route x y d e
  let b := route x y e d
  have A := covers n y up (faces_word pd pe)
  have B := covers n y up (faces_word pe pd)
  have ca : candidate (board n (x,y)) d e (pack n a) :=
    ⟨_,(orders_two d e _).mpr (Or.inl rfl),A.1⟩
  have cb : candidate (board n (x,y)) d e (pack n b) :=
    ⟨_,(orders_two d e _).mpr (Or.inr rfl),B.1⟩
  rw [moves_iff]
  constructor
  · rintro ⟨⟨ds,mem,pfx⟩,best⟩
    have u : noWorse r.1 a.path := best _ ca
    have v : noWorse r.1 b.path := best _ cb
    rcases (orders_two d e ds).mp mem with eq|eq <;> subst ds
    · have eq' : r = pack n a := (A.2 _ _ pfx).2 (Nat.le_antisymm (A.2 _ _ pfx).1 u.1)
      subst r
      exact Or.inl ⟨rfl,v⟩
    have eq' : r = pack n b := (B.2 _ _ pfx).2 (Nat.le_antisymm (B.2 _ _ pfx).1 v.1)
    subst r
    exact Or.inr ⟨rfl,u⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · refine ⟨ca,?_⟩
    rintro _ ⟨ds,mem,pfx⟩
    rcases (orders_two d e ds).mp mem with eq|eq <;> subst ds
    · exact A.best pfx
    exact trans h (B.best pfx)
  refine ⟨cb,?_⟩
  rintro _ ⟨ds,mem,pfx⟩
  rcases (orders_two d e ds).mp mem with eq|eq <;> subst ds
  · exact trans h (A.best pfx)
  exact B.best pfx

#print axioms two
end DoubleSix.Lone
