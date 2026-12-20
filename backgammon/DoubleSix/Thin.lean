import DoubleSix.Padded

/-! On the full separated domain, erase all borne-off pieces during
move generation. This preserves endpoints, up to order and padding. -/
namespace DoubleSix.Rules.Race
def thin (a : Side) := a.filter (fun p => decide (0 < p))
def Same (a b : Side) := (thin a).Perm (thin b)

instance (a b) : Decidable (Same a b) := by unfold Same; infer_instance

variable {a b c x : Side} {p d e : Nat} {ds : List Nat}

theorem Same.symm (h : Same a b) : Same b a := List.Perm.symm h
theorem Same.trans (h : Same a b) (v : Same b c) : Same a c := List.Perm.trans h v

theorem Same.mem (h : Same a b) (m : p ∈ a) (u : 0 < p) : p ∈ b := by
  have i : p ∈ thin a := List.mem_filter.mpr ⟨m,decide_eq_true u⟩
  exact (List.mem_filter.mp ((List.Perm.mem_iff h).mp i)).1

theorem Same.live (h : Same a b) : active a ↔ active b := by
  constructor
  · rintro ⟨i,m,l⟩
    exact ⟨i,h.mem m l,l⟩
  rintro ⟨i,m,l⟩
  exact ⟨i,h.symm.mem m l,l⟩

theorem Same.high (h : Same a b) (q : Nat) (m : ∀ i ∈ a, i ≤ q) :
    ∀ i ∈ b, i ≤ q := by
  intro i hi
  cases Nat.eq_zero_or_pos i with
  | inl g => omega
  | inr g => exact m i (h.symm.mem hi g)

theorem Same.step (h : Same a b) (w : permitted a d p) : permitted b d p := by
  obtain ⟨i,l,g|⟨u,v⟩⟩ := w
  · exact ⟨h.mem i l,l,.inl g⟩
  exact ⟨h.mem i l,l,.inr ⟨h.high _ u,v.imp_right (h.high _)⟩⟩

theorem Same.go (h : Same a b) (p d : Nat) : Same (advance a d p) (advance b d p) := by
  have q := List.Perm.erase p h
  simp only [thin,List.erase_filter] at q
  simp only [Same,advance,thin,List.filter_cons]
  split
  · exact q.cons _
  exact q

theorem Same.trace (h : Same a b) (u : x ∈ run a ds) : ∃ y ∈ run b ds, Same x y := by
  induction ds generalizing a b with
  | nil =>
    simp only [run,List.mem_singleton] at *
    exact ⟨_,rfl,u.symm ▸ h⟩
  | cons d ds ih =>
    rcases run_cons.mp u with ⟨rfl,v⟩|⟨p,g,m⟩
    · exact ⟨b,run_cons.mpr (.inl ⟨rfl,mt h.live.mpr v⟩),h⟩
    obtain ⟨y,w,t⟩ := ih (h.go p d) m
    exact ⟨y,run_cons.mpr (.inr ⟨p,h.step g,w⟩),t⟩

theorem Same.turn (h : Same a b) (w : x ∈ ends a d e) :
    ∃ y ∈ ends b d e, Same x y := by
  obtain ⟨l,i,j⟩ := List.mem_flatMap.mp w
  obtain ⟨y,m,f⟩ := h.trace j
  exact ⟨y,List.mem_flatMap.mpr ⟨l,i,m⟩,f⟩

#print axioms Same.turn
end DoubleSix.Rules.Race
