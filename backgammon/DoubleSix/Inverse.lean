import DoubleSix.Placement
import DoubleSix.Offset

namespace DoubleSix.Static
open DoubleSix.Rules

def fill (n : ℕ) (v : Profile) : Board :=
  (side front (first v) (n-mass (first v) 24),side back (second v) (n-mass (second v) 24))
def restore (n : ℕ) (l : Word) := fill n (read 24 l)

theorem side_tag (v : Profile) (a b : ℕ) : tag
    (side front (first v) a,side back (second v) b) = put v 24 := by
  unfold tag
  apply put_ext
  intro i u
  simp only [cells,histogram,side_count _ _ _ i u,first,second]

theorem fill_tag (n : ℕ) (v : Profile) : tag (fill n v) = put v 24 := by
  unfold fill
  exact side_tag v _ _

theorem realizes {n : ℕ} {l : Word} (h : l ∈ words n 24 (root n)) :
    live n (restore n l) ∧ tag (restore n l) = l := by
  have e : tag (restore n l) = l := (fill_tag _ _).trans (put_read h)
  refine ⟨(tag_iff ?_).mp (e.symm ▸ h),e⟩
  have f := (put_iff (n := n) (s := root n) (p := 24) (v := read 24 l)
    le_rfl le_rfl).mp (by rw [put_read h]; exact h)
  refine ⟨?_,?_,side_bounds _ _ _,side_bounds _ _ _⟩
  · exact (side_length _ _ _).trans (Nat.sub_add_cancel f.1)
  · exact (side_length _ _ _).trans (Nat.sub_add_cancel f.2.1)

theorem put_inj {v w : Profile} {p : ℕ} (e : put v p = put w p) (i : ℕ) (u : i ≤ p) :
    v i = w i := by
  induction p with
  | zero =>
    obtain rfl : i=0 := by omega
    exact (List.cons.inj e).1
  | succ p ih =>
    rw [put,put,List.cons.injEq] at e
    by_cases k : i=p+1
    · exact k.symm ▸ e.1
    exact ih e.2 (by omega)

theorem identifier {n : ℕ} {b c : Board} (h : shape n b) (k : shape n c) :
    tag b = tag c ↔ Perm b c := by
  constructor
  · intro e
    have get : ∀ i ≤ 24, cells b i = cells c i := put_inj e
    suffices aux : ∀ (x y : Side) (z : Coordinate),
        x.length = n → y.length = n → onBoard x → onBoard y →
        (∀ i ≤ 24, x.count (z.label i) = y.count (z.label i)) → x.Perm y by
      exact ⟨aux _ _ front h.1 k.1 h.2.2.1 k.2.2.1 (fun i u => (Prod.mk.inj (get i u)).1),
        aux _ _ back h.2.1 k.2.1 h.2.2.2 k.2.2.2 (fun i u => (Prod.mk.inj (get i u)).2)⟩
    intro x y z lx ly u v a
    have m : ∀ p ≤ 24, mass (histogram z x) p = mass (histogram z y) p := by
      intro p
      induction p with
      | zero => exact a 0
      | succ p ih =>
        intro r
        rw [mass,mass,ih (by omega)]
        exact congrArg (· + _) (a _ r)
    apply List.perm_iff_count.mpr
    intro j
    by_cases d : j=0
    · subst j
      have := m 24 le_rfl
      have := accounting z u
      have := accounting z v
      omega
    by_cases bnd : j ≤ 25
    · obtain ⟨i,l,rfl⟩ := z.full j (by omega) bnd
      exact a i l
    · rw [List.count_eq_zero_of_not_mem (fun t => bnd (u j t)),
        List.count_eq_zero_of_not_mem (fun t => bnd (v j t))]
  · intro h
    apply put_ext
    intro i _
    exact Prod.ext (h.1.count_eq _) (h.2.count_eq _)

theorem shape_of_live {n : ℕ} {b : Board} (h : live n b) : shape n b :=
  ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩

theorem recovers {n : ℕ} {b : Board} (h : live n b) : Perm (restore n (tag b)) b := by
  have sh := shape_of_live h
  obtain ⟨a,e⟩ := realizes ((tag_iff sh).mpr h)
  exact (identifier (shape_of_live a) sh).mp e

def rank (n : ℕ) (w : Table) (b : Board) := encode n w 24 (root n) (tag b)
def unrank (n : ℕ) (w : Table) (i : ℕ) := (decode n w 24 (root n) i).map (restore n)

theorem forward {n : ℕ} {w : Table} (ok : allLevels n w) {b : Board} (h : live n b) :
    rank n w b < total n 24 (root n) ∧
    ∃ c, unrank n w (rank n w b) = some c ∧ live n c ∧ Perm c b := by
  have m := (tag_iff (shape_of_live h)).mpr h
  refine ⟨code_range ok le_rfl le_rfl m,_,?_,(realizes m).1,recovers h⟩
  unfold unrank rank
  rw [(code_get ok le_rfl le_rfl le_rfl m).2]
  rfl

theorem backward {n : ℕ} {w : Table} (ok : allLevels n w) {i : ℕ}
    (h : i < total n 24 (root n)) :
    ∃ b, unrank n w i = some b ∧ live n b ∧ rank n w b = i := by
  obtain ⟨l,m,e,d⟩ := code_all ok le_rfl le_rfl h
  refine ⟨_,?_,(realizes m).1,?_⟩
  · rw [unrank,d]; rfl
  · rw [rank,(realizes m).2,e]

theorem injective {n : ℕ} {w : Table} (ok : allLevels n w) {a b : Board}
    (h : live n a) (g : live n b) : rank n w a = rank n w b ↔ Perm a b := by
  rw [← identifier (shape_of_live h) (shape_of_live g)]
  constructor
  · intro eq
    have left := (code_get ok le_rfl le_rfl le_rfl ((tag_iff (shape_of_live h)).mpr h)).2
    have right := (code_get ok le_rfl le_rfl le_rfl ((tag_iff (shape_of_live g)).mpr g)).2
    unfold rank at eq
    rw [eq,right] at left
    exact (Option.some.inj left).symm
  · exact congrArg (encode n w 24 (root n))

#print axioms forward
#print axioms backward
#print axioms injective
end DoubleSix.Static
