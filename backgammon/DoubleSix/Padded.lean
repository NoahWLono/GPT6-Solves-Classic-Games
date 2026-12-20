import DoubleSix.Quota

namespace DoubleSix.Rules.Race
instance (a : Side) (d p : Nat) : Decidable (permitted a d p) := by
  unfold permitted
  infer_instance
instance (a : Side) : Decidable (active a) := by unfold active; infer_instance

def run (a : Side) : List Nat → List Side
| [] => [a]
| d::ds => (if active a then [] else [a]) ++
    (a.filter fun p => decide (permitted a d p)).flatMap (fun p => run (advance a d p) ds)

def ends (s : Side) (d e : Nat) := (orders d e).flatMap fun ds => run s ds

variable {a x : Side} {b z : Board} {n d e p : Nat} {ds : List Nat} {tr : Path}

theorem run_cons :
    x ∈ run a (d::ds) ↔ (x=a ∧ ¬active a) ∨
      ∃ p, permitted a d p ∧ x ∈ run (advance a d p) ds := by
  simp only [run,List.mem_append,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  have t : x ∈ (if active a then [] else [a]) ↔ x=a ∧ ¬active a := by
    by_cases h : active a <;> simp [h]
  rw [t]
  exact or_congr Iff.rfl ⟨fun ⟨p,⟨_,m⟩,rest⟩ => ⟨p,m,rest⟩,
    fun ⟨p,m,r⟩ => ⟨p,⟨m.1,m⟩,r⟩⟩

theorem to_prefix (v : Valid n b) (sep : apart b) (o : active b.2)
    (f : ∀ k ∈ ds, die k) (h : x ∈ run b.1 ds) :
    ∃ tr, Prefix b ds tr (x,b.2) ∧ (tr.length=ds.length ∨ ¬active x) := by
  induction ds generalizing b with
  | nil =>
    simp [run] at h; subst x; exact ⟨_,.nil _ _,.inl rfl⟩
  | cons d ds ih =>
    rcases run_cons.mp h with ⟨rfl,no⟩|⟨p,move,m⟩
    · exact ⟨_,.nil _ _,.inr no⟩
    · have allow := (independence v sep o (f d List.mem_cons_self)).mpr move
      have eq := no_hit sep allow
      obtain ⟨tr,pr,done⟩ := ih (preserve v allow) (stays sep allow)
        (by rw [eq]; exact o) (fun k hk => f k (List.mem_cons_of_mem _ hk)) (by rw [eq]; exact m)
      have same : (applyStep b d p).2=b.2 := by rw [eq]
      rw [same] at pr
      exact ⟨_,.more allow pr,by simpa using done⟩

theorem of_prefix (v : Valid n b) (sep : apart b) (o : active b.2)
    (h : Prefix b ds tr z) (done : tr.length=ds.length ∨ ¬active z.1) :
    z.1 ∈ run b.1 ds := by
  induction h with
  | nil b ds =>
    cases ds with
    | nil => simp [run]
    | cons d ds => exact run_cons.mpr (.inl ⟨rfl,by simpa using done⟩)
  | more allow _ ih =>
    have eq := no_hit sep allow
    have m := ih (preserve v allow) (stays sep allow) (by rw [eq]; exact o)
      (by simpa using done)
    rw [eq] at m
    exact run_cons.mpr (.inr ⟨_,(independence v sep o ⟨allow.1,allow.2.1⟩).mp allow,m⟩)

theorem size (h : ds ∈ orders d e) : ds.length = if d=e then 4 else 2 := by
  by_cases r : d=e
  · simp [orders,r] at h; simp [h,r]
  · simp [orders,r] at h; rcases h with rfl|rfl <;> simp [r]

theorem endpoints (v : Valid n b) (sep : apart b) (o : active b.2)
    (hd : die d) (he : die e) :
    (∃ tr, (tr,z) ∈ moves b d e) ↔ z.2=b.2 ∧ z.1 ∈ ends b.1 d e := by
  constructor
  · rintro ⟨tr,m⟩
    obtain ⟨l,h,pr,done⟩ := uses v sep o hd he m
    exact ⟨(continuation pr sep).2,List.mem_flatMap.mpr ⟨l,h,of_prefix v sep o pr done⟩⟩
  · rintro ⟨same,h⟩
    obtain ⟨l,m,member⟩ := List.mem_flatMap.mp h
    obtain ⟨tr,pr,finish⟩ := to_prefix v sep o (face hd he m) member
    rw [← same] at pr
    change Prefix b l tr z at pr
    by_cases full : tr.length=l.length
    · refine ⟨tr,(moves_iff _ _ _ _).mpr ⟨⟨l,m,pr⟩,?_⟩⟩
      rintro r ⟨w,t,p⟩
      have le := enough p
      have s := size m
      have q := size t
      change noWorse tr r.1
      unfold noWorse
      exact ⟨by omega,by split at s <;> omega⟩
    · obtain ⟨r,hr⟩ := moves_exist b d e
      have eq := finishes v sep hd he m pr (finish.resolve_left full)
        (Nat.lt_of_le_of_ne (enough pr) full) hr
      exact ⟨r.1,by rw [← eq]; exact hr⟩

theorem home_step (h : ∀ i ∈ a, i ≤ 6) :
    permitted a d p ↔ p ∈ a ∧ 0 < p ∧ (d ≤ p ∨ ∀ j ∈ a, j ≤ p) := by
  unfold permitted
  constructor
  · rintro ⟨m,l,gt|⟨_,eq|big⟩⟩
    · exact ⟨m,l,.inl (by omega)⟩
    · exact ⟨m,l,.inl (by omega)⟩
    · exact ⟨m,l,.inr big⟩
  · rintro ⟨m,l,le|big⟩
    · rcases Nat.eq_or_lt_of_le le with rfl|gt
      · exact ⟨m,l,.inr ⟨h,.inl rfl⟩⟩
      · exact ⟨m,l,.inl gt⟩
    · exact ⟨m,l,.inr ⟨h,.inr big⟩⟩

#print axioms endpoints
end DoubleSix.Rules.Race
