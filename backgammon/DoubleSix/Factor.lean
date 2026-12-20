import DoubleSix.Rules

/-! One optimized suffix per child suffices even though a first move may
block the second. Preserve number of dice used, then first die if only
one, then the payload. Values are viewed from the moving side. -/
namespace DoubleSix.Factor
open DoubleSix.Rules

abbrev Price := Board → Nat

def Tops (v : Price) (a b : Result) : Prop :=
  noWorse a.1 b.1 ∧ (noWorse b.1 a.1 → v b.2 ≤ v a.2)

instance (v : Price) (a b : Result) : Decidable (Tops v a b) := by
  unfold Tops
  infer_instance

theorem refl (v : Price) (a : Result) : Tops v a a :=
  ⟨⟨Nat.le_refl _,fun _ _ => Nat.le_refl _⟩,fun _ => Nat.le_refl _⟩

theorem trans {v : Price} {a b c : Result} (ha : Tops v a b) (hb : Tops v b c) :
    Tops v a c := by
  unfold Tops noWorse at *
  omega

theorem total (v : Price) (a b : Result) : Tops v a b ∨ Tops v b a := by
  unfold Tops noWorse
  omega

def push (d p : Nat) (r : Result) : Result := ((d,p)::r.1,r.2)

def lift (b : Board) (d : Nat) (tail : Board → Result) :=
  ((List.range 26).filter fun p => decide (Allows b d p)).map fun p =>
    push d p (tail (applyStep b d p))

def best (v : Price) (a b : Result) := if Tops v a b then a else b

def pick (v : Price) (a : Result) : List Result → Result
  | [] => a
  | b::l => best v b (pick v a l)

theorem chosen (v : Price) (a b : Result) :
    (best v a b = a ∨ best v a b = b) ∧ Tops v (best v a b) a ∧ Tops v (best v a b) b := by
  unfold best
  split
  · rename_i h
    exact ⟨.inl rfl,refl _ _,h⟩
  · rename_i h
    exact ⟨.inr rfl,(total v a b).resolve_left h,refl _ _⟩

theorem picked (v : Price) (a : Result) (l : List Result) :
    pick v a l ∈ a::l ∧ ∀ b ∈ a::l, Tops v (pick v a l) b := by
  induction l with
  | nil =>
    exact ⟨List.mem_cons_self,by intro b h; rw [List.mem_singleton.mp h]; exact refl _ _⟩
  | cons b l ih =>
    rw [pick]
    obtain ⟨eq,x,y⟩ := chosen v b (pick v a l)
    constructor
    · rcases eq with e|e
      · simp [e]
      · rw [e]
        rcases List.mem_cons.mp ih.1 with w|w
        · simp [w]
        · simp [w]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact trans y (ih.2 _ List.mem_cons_self)
      rcases List.mem_cons.mp ht with rfl|ht
      · exact x
      · exact trans y (ih.2 _ (List.mem_cons_of_mem _ ht))

def fixed (v : Price) (b : Board) : List Nat → Result
  | [] => ([],b)
  | d::ds => pick v ([],b) (lift b d fun z => fixed v z ds)

def Has (b : Board) (l : List Nat) (r : Result) := Prefix b l r.1 r.2

theorem sameFirst {a b : Result} {l : List Nat} {z : Board}
    (ha : Has z l a) (hb : Has z l b) (eq : a.1.length = b.1.length) : noWorse b.1 a.1 := by
  refine ⟨Nat.le_of_eq eq,?_⟩
  rcases a with ⟨t,f⟩
  rcases b with ⟨s,g⟩
  unfold Has at ha hb
  dsimp only at ha hb ⊢
  cases ha <;> cases hb <;> simp

theorem extend {a b : Result} {l : List Nat} {z : Board} {v : Price}
    (ha : Has z l a) (hb : Has z l b) (h : Tops v a b) (d p : Nat) :
    Tops v (push d p a) (push d p b) := by
  have le := h.1.1
  simp only [Tops,noWorse,push,List.length_cons,List.headD_cons]
  refine ⟨⟨by omega,fun _ _ => Nat.le_refl _⟩,fun y => h.2 (sameFirst ha hb ?_)⟩
  omega

theorem optimize (v : Price) (b : Board) (l : List Nat) :
    Has b l (fixed v b l) ∧ ∀ r, Has b l r → Tops v (fixed v b l) r := by
  induction l generalizing b with
  | nil =>
    refine ⟨.nil _ _,?_⟩
    rintro ⟨t,f⟩ h
    change Prefix b [] t f at h
    cases h
    exact refl _ _
  | cons d l ih =>
    rw [fixed]
    obtain ⟨mem,top⟩ := picked v ([],b) (lift b d fun z => fixed v z l)
    constructor
    · rcases List.mem_cons.mp mem with e|e
      · rw [e]; exact .nil _ _
      · obtain ⟨p,m,eq⟩ := List.mem_map.mp e
        rw [←eq]
        have h := of_decide_eq_true (List.mem_filter.mp m).2
        exact .more h (ih _).1
    · rintro ⟨tr,z⟩ h
      change Prefix b (d::l) tr z at h
      cases h with
      | nil => exact top _ List.mem_cons_self
      | @more _ _ p _ t _ w q =>
        have m : p ∈ (List.range 26).filter (fun r => decide (Allows b d r)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le w.2.2.2.2.1),decide_eq_true w⟩
        obtain ⟨a,u⟩ := ih (applyStep b d p)
        have t' : Has (applyStep b d p) l (t,z) := q
        exact trans (top _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,m,rfl⟩)))
          (extend a t' (u _ t') d p)

def solve (v : Price) (b : Board) (d e : Nat) :=
  if d=e then fixed v b [d,d,d,d] else best v (fixed v b [d,e]) (fixed v b [e,d])

theorem reduceOrders (v : Price) (b : Board) (d e : Nat) :
    candidate b d e (solve v b d e) ∧
    ∀ r, candidate b d e r → Tops v (solve v b d e) r := by
  by_cases eq : d=e
  · subst e
    simp only [solve,if_pos,candidate,orders,List.mem_singleton]
    obtain ⟨h,t⟩ := optimize v b [d,d,d,d]
    refine ⟨⟨_,rfl,h⟩,?_⟩
    rintro r ⟨l,rfl,a⟩
    exact t r a
  simp only [solve,eq,if_false,candidate,orders,List.mem_cons,List.not_mem_nil,or_false]
  obtain ⟨m,x,y⟩ := chosen v (fixed v b [d,e]) (fixed v b [e,d])
  constructor
  · rcases m with u|u
    · rw [u]; exact ⟨_,.inl rfl,(optimize v b _).1⟩
    · rw [u]; exact ⟨_,.inr rfl,(optimize v b _).1⟩
  · rintro r ⟨l,h,p⟩
    rcases h with rfl|rfl
    · exact trans x ((optimize v b _).2 r p)
    · exact trans y ((optimize v b _).2 r p)

theorem optimal (v : Price) (b : Board) (d e : Nat) :
    solve v b d e ∈ moves b d e ∧
    ∀ r ∈ moves b d e, v r.2 ≤ v (solve v b d e).2 := by
  obtain ⟨h,t⟩ := reduceOrders v b d e
  refine ⟨(moves_iff _ _ _ _).mpr ⟨h,fun r a => (t r a).1⟩,?_⟩
  intro r hr
  have u := (moves_iff _ _ _ _).mp hr
  exact (t r u.1).2 (u.2 _ h)

#print axioms optimal
end DoubleSix.Factor
