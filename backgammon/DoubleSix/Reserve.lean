import DoubleSix.Burden

/-! In the unbarred mover case a zero-cost hit needs a made point
three pips above its target in the other frame. In the barred mover
case with unbarred opponent, two opposing blots six apart are impossible.
In either case there are at most two exceptional hits available. -/
namespace DoubleSix.Rules.Burden

open DoubleSix.Rules.Stride (mobile blocked)

variable {b z : Board} {p q n : Nat} {tr : Path} {ds : List Nat}

def gated (b : Board) := ∀ i ∈ b.1, 6 < i → i ≤ 25 →
  2 ≤ b.2.count (31-i) ∨ 2 ≤ b.2.count (28-i)

theorem gates (h : ¬mobile b) (free : 25 ∉ b.1) : gated b :=
  fun _ hp lo hi => Or.inl (blocked h hp lo hi (fun k => (free k).elim))

theorem decrease (a : Allows b 3 p) (low : q < 25) :
    (applyStep b 3 p).2.count q ≤ b.2.count q ∧
    ((applyStep b 3 p).2.count q ≠ b.2.count q →
      b.2.count q = 1 ∧ (applyStep b 3 p).2.count q = 0) := by
  by_cases hit : blot b 3 p
  · by_cases eq : q=25-(p-3)
    · rw [eq,(hitting a hit).2,hit.2]
      simp
    have ne : 25 ≠ q := by omega
    simp [applyStep,hit,List.count_cons,ne,Ne.symm ne,List.count_erase_of_ne,
      eq,Ne.symm eq]
  · simp [applyStep,hit]

theorem preserve_two (a : Allows b 3 p) (low : q < 25) (many : 2 ≤ b.2.count q) :
    2 ≤ (applyStep b 3 p).2.count q := by
  have e := (decrease a low).2
  omega

theorem stay (a : Allows b 3 p) (h : gated b) : gated (applyStep b 3 p) := by
  intro i mem lo hi
  have m : 2 ≤ b.2.count (31-i) ∨ 2 ≤ b.2.count (28-i) := by
    rcases List.mem_cons.mp mem with e|u
    · have high := a.2.2.2.2.1
      have legal := a.2.2.2.2.2.2
      rw [if_pos (by omega : 3 < p)] at legal
      rcases h p a.2.2.1 (by omega) high with w|w
      · right
        rw [show 28-i=31-p by omega]
        exact w
      · rw [show 28-p = 25-(p-3) by omega] at w; omega
    · exact h i (List.mem_of_mem_erase u) lo hi
  exact m.imp (preserve_two a (by omega)) (preserve_two a (by omega))

def token (guard : Bool) (s : Side) (q : Nat) :=
  if s.count q=1 ∧ (guard=true → 2 ≤ s.count (q+3)) then 1 else 0

def pool (guard : Bool) (s : Side) :=
  token guard s 10 + token guard s 13 + token guard s 16 + token guard s 19

theorem pair (s : Side) (q : Nat) : token true s q + token true s (q+3) ≤ 1 := by
  unfold token
  simp only [forall_const]
  split <;> split <;> omega

theorem pool_gated (s : Side) : pool true s ≤ 2 := by
  have a := pair s 10
  have c := pair s 16
  unfold pool
  simp only [Nat.reduceAdd] at a c
  omega

theorem space (v : Valid n b) (no : ¬mobile b.swap) (free : 25 ∉ b.2)
    (q : Nat) (lo : 6 < q) (hi : q ≤ 18) :
    token false b.2 q + token false b.2 (q+6) ≤ 1 := by
  have diff : q ∈ b.2 → q+6 ∉ b.2 := by
    intro h m
    have j := blocked no (p:=q+6) m (by omega) (by omega) (fun t => (free t).elim)
    rw [show 31-(q+6)=25-q by omega] at j
    have empty := (valid_swap v).2.2.2.2 q h (by omega) (by omega)
    have o : 25-q ∈ b.1 := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) j)
    exact empty o
  unfold token
  simp only [Bool.false_eq_true,false_implies,implies_true,and_true]
  split <;> split <;> try omega
  rename_i left right
  exact (diff (List.count_pos_iff.mp (by rw [left]; decide))
    (List.count_pos_iff.mp (by rw [right]; decide))).elim

theorem pool_free (v : Valid n b) (no : ¬mobile b.swap) (free : 25 ∉ b.2) :
    pool false b.2 ≤ 2 := by
  have a := space v no free 10 (by decide) (by decide)
  have c := space v no free 13 (by decide) (by decide)
  unfold pool
  simp only [Nat.reduceAdd] at a c
  omega

variable {g : Bool}

theorem token_mono (a : Allows b 3 p) (hi : q ≤ 19) :
    token g (applyStep b 3 p).2 q ≤ token g b.2 q := by
  unfold token
  split
  · rename_i h
    obtain ⟨l,r⟩ := decrease a (q:=q) (by omega)
    have j : b.2.count q=1 := by have := h.1; omega
    have t := (decrease a (q:=q+3) (by omega)).1
    exact Nat.le_of_eq (if_pos ⟨j,fun he => Nat.le_trans (h.2 he) t⟩).symm
  · omega

theorem spend (a : Allows b 3 p) (h : g=true → gated b) (r : costly b p) :
    pool g (applyStep b 3 p).2 + 1 ≤ pool g b.2 := by
  have old : token g b.2 (25-(p-3))=1 := by
    apply if_pos
    refine ⟨r.1.2,?_⟩
    intro hg
    have x := r.2
    unfold risk at x
    rcases h hg _ a.2.2.1 (by omega) a.2.2.2.2.1 with ok|bad
    · rwa [show 25-(p-3)+3=31-p by omega]
    · have w := r.1.2; rw [show 28-p=25-(p-3) by omega] at bad; omega
  have gone : token g (applyStep b 3 p).2 (25-(p-3))=0 := by
    simp [token,(hitting a r.1).2]
  have a1 := token_mono (g:=g) a (q:=10) (by decide)
  have a2 := token_mono (g:=g) a (q:=13) (by decide)
  have a3 := token_mono (g:=g) a (q:=16) (by decide)
  have a4 := token_mono (g:=g) a (q:=19) (by decide)
  unfold pool
  rcases r.2 with eq|eq|eq|eq <;> rw [eq] at old gone <;> omega

theorem budget (m : Prefix b ds tr z) (threes : ∀ i ∈ ds, i=3)
    (h : g=true → gated b) :
    base z + tr.length + pool g z.2 ≤ base b + pool g b.2 := by
  induction m with
  | nil => simp
  | @more w i u _ _ _ a _ ih =>
    have eq := threes i List.mem_cons_self
    subst i
    have k := ih (fun j hj => threes j (List.mem_cons_of_mem _ hj)) (fun hg => stay a (h hg))
    rw [List.length_cons]
    by_cases high : costly w u
    · have y := spend a h high
      have t := weak a
      omega
    have y := earn a high
    have u1 := token_mono (g:=g) a (q:=10) (by decide)
    have u2 := token_mono (g:=g) a (q:=13) (by decide)
    have u3 := token_mono (g:=g) a (q:=16) (by decide)
    have u4 := token_mono (g:=g) a (q:=19) (by decide)
    unfold pool at *
    omega

#print axioms budget
end DoubleSix.Rules.Burden
