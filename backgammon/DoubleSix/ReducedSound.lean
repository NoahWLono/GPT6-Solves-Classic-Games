import DoubleSix.Reduced

/-! The generator returns exactly the successors of legal complete turns.
Prefix is independent of the list traversals, choices and filtering. -/
namespace DoubleSix.Reduced
variable {h : Nat} {b z : Board} {d : Roll} {t : Data}

inductive Prefix (h : Nat) : Board → List Nat → Nat → Board → Prop
  | nil (b ds) : Prefix h b ds 0 b
  | step {b p d ds k z} (src : contains b.1 p) (ok : allowed h b d p)
      (rest : Prefix h (move h b d p) ds k z) : Prefix h b (d::ds) (k+1) z

def Feasible (h : Nat) (b : Board) (r : Roll) (i : Nat) (z : Board) : Prop :=
  ∃ ds ∈ orders r, ∃ n, Prefix h b ds n z.swap ∧ priority ds n = i

def Turn (h : Nat) (b : Board) (r : Roll) (z : Board) : Prop :=
  ∃ i, Feasible h b r i z ∧ ∀ j w, Feasible h b r j w → j ≤ i

theorem sources_iff (s : Side) (p : Nat) : p ∈ sources s ↔ contains s p := by
  by_cases h : s.1=s.2 <;> simp [sources,h,contains,eq_comm]

theorem next_iff (h : Nat) (b z : Board) (d : Nat) :
    z ∈ next h b d ↔ ∃ p, contains b.1 p ∧ allowed h b d p ∧ move h b d p=z := by
  simp only [next,List.mem_map,List.mem_filter,sources_iff,decide_eq_true_eq,and_assoc]

theorem prefixes_iff (h : Nat) (b : Board) (ds : List Nat) (n : Nat) (z : Board) :
    (n,z) ∈ prefixes h b ds ↔ Prefix h b ds n z := by
  induction ds generalizing b n with
  | nil =>
    constructor
    · simp only [prefixes,List.mem_singleton,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩; exact .nil _ _
    · intro p; cases p; exact List.mem_cons_self
  | cons d ds ih =>
    simp only [prefixes,List.mem_cons,Prod.mk.injEq,List.mem_flatMap,next_iff,List.mem_map]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨v,⟨p,src,ok,rfl⟩,⟨m,y⟩,mem,rfl,rfl⟩)
      · exact .nil _ _
      · exact .step src ok ((ih _ _).mp mem)
    · intro p
      cases p with
      | nil => exact .inl ⟨rfl,rfl⟩
      | @step b p _ _ k z src ok rest =>
        exact .inr ⟨_,⟨p,src,ok,rfl⟩,(k,z),(ih _ _).mpr rest,rfl,rfl⟩

theorem candidate_iff (h : Nat) (b : Board) (d : Roll) (i : Nat) (z : Board) :
    (i,z) ∈ candidates h b d ↔ Feasible h b d i z := by
  simp only [candidates,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Feasible]
  constructor
  · rintro ⟨ds,hd,⟨n,w⟩,m,rfl,rfl⟩
    exact ⟨ds,hd,n,(prefixes_iff _ _ _ _ _).mp m,rfl⟩
  · rintro ⟨ds,hd,n,ok,rfl⟩
    exact ⟨ds,hd,(n,z.swap),(prefixes_iff _ _ _ _ _).mpr ok,rfl,rfl⟩

theorem below {a : Nat} {l : List Nat} (m : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem top {k : Nat} {l : List Nat} (m : ∀ a ∈ l, a ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    exact Nat.max_le.mpr ⟨m _ List.mem_cons_self,ih (fun _ e => m _ (List.mem_cons_of_mem _ e))⟩

theorem endpoints_iff (h : Nat) (b z : Board) (d : Roll) :
    z ∈ endpoints h b d ↔ Turn h b d z := by
  simp only [endpoints,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,y⟩,⟨m,e⟩,rfl⟩
    refine ⟨i,(candidate_iff _ _ _ _ _).mp m,fun j w ok => ?_⟩
    change i = _ at e
    rw [e]
    exact below (List.mem_map.mpr ⟨(j,w),(candidate_iff _ _ _ _ _).mpr ok,rfl⟩)
  · rintro ⟨i,m,hi⟩
    have mem := (candidate_iff _ _ _ _ _).mpr m
    refine ⟨(i,z),⟨mem,Nat.le_antisymm (below (List.mem_map.mpr ⟨_,mem,rfl⟩)) (top ?_)⟩,rfl⟩
    intro a ha
    obtain ⟨⟨j,w⟩,e,rfl⟩ := List.mem_map.mp ha
    exact hi j w ((candidate_iff _ _ _ _ _).mp e)

theorem members {a : Side} (m : live h a) : a ∈ sides h :=
  List.mem_flatMap.mpr ⟨a.2,List.mem_range.mpr (Nat.lt_succ_of_le m.2.2),
    List.mem_map.mpr ⟨a.1,List.mem_range.mpr (Nat.lt_succ_of_le m.1),rfl⟩⟩

theorem checked (c : certificate h t) (v : legal h b) : check h t b :=
  c.2.2 _ (members v.1) _ (members v.2.1) v

theorem value_row (c : certificate h t) (v : legal h b) (s : Bool) : row h t s b := by
  cases s
  · exact (checked c v).2.1
  · exact (checked c v).2.2.1

theorem child_limit (c : certificate h t) (v : legal h b) (s : Bool)
    (r : d ∈ rolls) (m : z ∈ endpoints h b d) : child h t s z ≤ 6*t.scale s := by
  have hz := ((checked c v).1 _ r).2 _ m
  unfold child
  split
  · exact Nat.mul_le_mul_right _ (by omega)
  · rename_i no
    exact (value_row c (hz.resolve_left no) s).1

theorem smallest {a : Nat} {l : List Nat} (m : a ∈ l) (k : Nat) : l.foldr min k ≤ a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih e)

theorem selected {l : List Nat} (ne : l ≠ []) (k : Nat) (all : ∀ i ∈ l, i ≤ k) :
    l.foldr min k ∈ l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs=[]
    · subst xs
      simp [Nat.min_eq_left (show x ≤ k from all x List.mem_cons_self)]
    · rw [List.foldr_cons]
      rw [Nat.min_def]
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h fun _ z => all _ (List.mem_cons_of_mem _ z))

theorem optimum (c : certificate h t) (v : legal h b) (s : Bool) (r : d ∈ rolls) :
    ∃ z, Turn h b d z ∧ child h t s z = best h t s b d ∧
      ∀ y, Turn h b d y → child h t s z ≤ child h t s y := by
  have ne : (endpoints h b d).map (child h t s) ≠ [] := by
    simpa only [ne_eq,List.map_eq_nil_iff] using ((checked c v).1 _ r).1
  have m := selected ne (6*t.scale s) (by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact child_limit c v s r hy)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp m
  refine ⟨z,(endpoints_iff _ _ _ _).mp hz,eq,fun y hy => ?_⟩
  rw [eq]
  exact smallest (List.mem_map.mpr ⟨y,(endpoints_iff _ _ _ _).mpr hy,rfl⟩) _

#print axioms endpoints_iff
#print axioms optimum
end DoubleSix.Reduced
