import DoubleSix.ElimEdge

/-! Remove a bounded variable by substituting candidate zeros.
At a reconstruction step we deliberately take the largest feasible
candidate. Ties and zero-length feasible components are admitted. -/
namespace DoubleSix.Eliminate
open DoubleSix.Piecewise Function Set

variable {S : Type}

def bounded {R : Type} [LE R] [OfNat R 6] [Neg R] (t : R) : Prop :=
  -6 ≤ t ∧ t ≤ 6

def guard (k : S) (a : Expr S) : Expr S :=
  .pick false a (.pick false (.add (.state k) (.number (-6)))
    (.add (.number (-6)) (.scale (-1) (.state k))))

theorem guard_ok (x : S → ℝ) (k : S) (a : Expr S) :
    value x (guard k a) ≤ 0 ↔ value x a ≤ 0 ∧ bounded (x k) := by
  simp only [guard,value,max_le_iff,Bool.false_eq_true,if_false,bounded]
  push_cast
  constructor
  · rintro ⟨v,l,r⟩
    exact ⟨v,by linarith,by linarith⟩
  rintro ⟨v,l,r⟩
  exact ⟨v,by linarith,by linarith⟩

def anyOf : List (Expr S) → Expr S
| [] => .number 1
| a::b => .pick true a (anyOf b)

theorem any_iff (x : S → ℝ) (l : List (Expr S)) :
    value x (anyOf l) ≤ 0 ↔ ∃ a ∈ l, value x a ≤ 0 := by
  induction l with
  | nil => simp [anyOf,value]
  | cons a l ih => simp [anyOf,value,min_le_iff,ih]

variable [DecidableEq S] {k : S} {a : Expr S} {x : S → ℝ} {t : ℝ}

def remove (k : S) (a : Expr S) :=
  let g := guard k a
  anyOf ((choices k g).map fun c => replace k c g)

theorem guarded (le : value (update x k t) a ≤ 0) (ok : bounded t) :
    ∃ b ∈ choices k (guard k a), IsGreatest
      {z | value (update x k z) (guard k a) ≤ 0} (value x b) := by
  apply maximum
  · exact ⟨t,(guard_ok _ _ _).mpr ⟨le,by simpa using ok⟩⟩
  refine ⟨6,fun z h => ?_⟩
  simpa using ((guard_ok _ _ _).mp h).2.2

theorem remove_iff (x : S → ℝ) (k : S) (a : Expr S) :
    value x (remove k a) ≤ 0 ↔ ∃ z, bounded z ∧ value (update x k z) a ≤ 0 := by
  unfold remove
  dsimp only
  rw [any_iff]
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    rw [replacement,guard_ok] at h
    exact ⟨value x u,by simpa using h.2,h.1⟩
  rintro ⟨z,ok,h⟩
  obtain ⟨b,m,g⟩ := guarded h ok
  exact ⟨_,List.mem_map_of_mem m,by rw [replacement]; exact g.1⟩

def scan (x : S → ℚ) (k : S) (a : Expr S) : List (Expr S) → ℚ
| [] => -7
| b::bs =>
  let t := Piecewise.read x b
  let old := scan x k a bs
  if Piecewise.read (update x k t) (guard k a) ≤ 0 then max t old else old

def selected (x : S → ℚ) (k : S) (a : Expr S) :=
  scan x k a (choices k (guard k a))

theorem exact_write (x : S → ℚ) (k : S) (t : ℚ) :
    Piecewise.cast (update x k t) = update (Piecewise.cast x) k (t:ℝ) := by
  funext i
  by_cases eq : i=k
  · subst i; simp [Piecewise.cast]
  simp [Piecewise.cast,update,eq]

theorem valid (x : S → ℚ) (k : S) (a : Expr S) (t : ℚ) :
    Piecewise.read (update x k t) (guard k a) ≤ 0 ↔
      value (update (Piecewise.cast x) k (t:ℝ)) (guard k a) ≤ 0 := by
  rw [← exact_write,← agree]
  exact_mod_cast Iff.rfl

theorem scan_ok (y : S → ℚ) (k : S) (a : Expr S) (l : List (Expr S)) :
    (scan y k a l = -7 ∨ Piecewise.read (update y k (scan y k a l)) (guard k a) ≤ 0) ∧
      ∀ b ∈ l, Piecewise.read (update y k (Piecewise.read y b)) (guard k a) ≤ 0 →
        Piecewise.read y b ≤ scan y k a l := by
  induction l with
  | nil => exact ⟨Or.inl rfl,fun _ h => by cases h⟩
  | cons b l ih =>
    rw [scan]
    split
    · rename_i good
      constructor
      · rcases le_total (Piecewise.read y b) (scan y k a l) with e|e
        · rw [max_eq_right e]; exact ih.1
        rw [max_eq_left e]
        exact Or.inr good
      intro c m yes
      rcases List.mem_cons.mp m with e|e
      · subst c; exact le_max_left _ _
      exact (ih.2 c e yes).trans (le_max_right _ _)
    rename_i bad
    refine ⟨ih.1,?_⟩
    intro c m yes
    rcases List.mem_cons.mp m with e|e
    · subst c; exact False.elim (bad yes)
    exact ih.2 c e yes

theorem select_ok (y : S → ℚ) (k : S) (a : Expr S)
    (le : value (update (Piecewise.cast y) k t) a ≤ 0) (ok : bounded t) :
    t ≤ (selected y k a:ℝ) ∧ bounded (selected y k a:ℝ) ∧
      value (Piecewise.cast (update y k (selected y k a))) a ≤ 0 := by
  obtain ⟨b,m,maxi⟩ := guarded le ok
  have bval := maxi.1
  change value (update _ _ _) (guard k a) ≤ 0 at bval
  rw [← agree, ← valid] at bval
  have scan := scan_ok y k a (choices k (guard k a))
  have lower : t ≤ value (Piecewise.cast y) b :=
    maxi.2 ((guard_ok _ _ _).mpr ⟨le,by simpa using ok⟩)
  have higher : t ≤ (selected y k a:ℝ) := by
    rw [← agree] at lower
    exact lower.trans (Rat.cast_le.mpr (scan.2 b m bval))
  have yes : Piecewise.read (update y k (selected y k a)) (guard k a) ≤ 0 := by
    rcases scan.1 with e|e
    · rw [selected,e] at higher
      push_cast at higher
      linarith only [higher,ok.1]
    exact e
  have e := (valid _ _ _ _).mp yes
  rw [guard_ok] at e
  rw [exact_write]
  exact ⟨higher,by simpa using e.2,e.1⟩

#print axioms remove_iff
#print axioms select_ok
end DoubleSix.Eliminate
