import DoubleSix.Inverse

/-! Rank and recover the narrower language for searches beginning at the
opening. There is no need to establish reachability of each included board. -/
namespace DoubleSix.Static
open DoubleSix.Rules

def recentRank (n : ℕ) (w : Table) (b : Board) := encode n w 24 (recent n) (tag b)
def recentUnrank (n : ℕ) (w : Table) (i : ℕ) := (decode n w 24 (recent n) i).map (restore n)

theorem recent_realizes {n : ℕ} {l : Word} (h : l ∈ words n 24 (recent n)) :
    (live n (restore n l) ∧ previous (restore n l)) ∧ tag (restore n l) = l := by
  have e : tag (restore n l) = l := (fill_tag _ _).trans (put_read h)
  refine ⟨(restricted ?_).mp (e.symm ▸ h),e⟩
  have f := (put_iff (n := n) (s := recent n) (p := 24) (v := read 24 l)
    le_rfl le_rfl).mp (by rw [put_read h]; exact h)
  refine ⟨?_,?_,side_bounds _ _ _,side_bounds _ _ _⟩
  · exact (side_length _ _ _).trans (Nat.sub_add_cancel f.1)
  · exact (side_length _ _ _).trans (Nat.sub_add_cancel f.2.1)

theorem recent_forward {n : ℕ} {w : Table} (ok : allLevels n w) {b : Board}
    (h : live n b) (p : previous b) :
    recentRank n w b < total n 24 (recent n) ∧
    ∃ c, recentUnrank n w (recentRank n w b) = some c ∧
      live n c ∧ previous c ∧ Perm c b := by
  have m := (restricted (shape_of_live h)).mpr ⟨h,p⟩
  obtain ⟨v,u⟩ := (recent_realizes m).1
  refine ⟨code_range ok le_rfl le_rfl m,_,?_,v,u,recovers h⟩
  unfold recentUnrank recentRank
  rw [(code_get ok le_rfl le_rfl le_rfl m).2]
  rfl

theorem recent_backward {n : ℕ} {w : Table} (ok : allLevels n w) {i : ℕ}
    (h : i < total n 24 (recent n)) :
    ∃ b, recentUnrank n w i = some b ∧ live n b ∧ previous b ∧ recentRank n w b = i := by
  obtain ⟨l,m,e,d⟩ := code_all ok le_rfl le_rfl h
  obtain ⟨v,u⟩ := (recent_realizes m).1
  refine ⟨_,?_,v,u,?_⟩
  · rw [recentUnrank,d]; rfl
  · rw [recentRank,(recent_realizes m).2,e]

theorem recent_injective {n : ℕ} {w : Table} (ok : allLevels n w) {a b : Board}
    (h : live n a) (g : live n b) (u : previous a) (v : previous b) :
    recentRank n w a = recentRank n w b ↔ Perm a b := by
  rw [← identifier (shape_of_live h) (shape_of_live g)]
  constructor
  · intro eq
    have left := (code_get ok le_rfl le_rfl le_rfl
      ((restricted (shape_of_live h)).mpr ⟨h,u⟩)).2
    have right := (code_get ok le_rfl le_rfl le_rfl
      ((restricted (shape_of_live g)).mpr ⟨g,v⟩)).2
    unfold recentRank at eq
    rw [eq,right] at left
    exact (Option.some.inj left).symm
  · exact congrArg (encode n w 24 (recent n))

#print axioms recent_forward
#print axioms recent_backward
#print axioms recent_injective
end DoubleSix.Static
