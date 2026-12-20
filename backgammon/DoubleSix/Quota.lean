import DoubleSix.Separated

/-! Padding a short terminal route with idle dice can produce an illegal
trace. It cannot introduce a new endpoint. A die at least t saves at
least one unit of t-work, and a die equal to t saves exactly one. -/
namespace DoubleSix.Rules.Race

def piece (t p : Nat) := if p=0 then 0 else (p-1)/t+1
def load (t : Nat) (s : Side) := (s.map (piece t)).sum
def countBig (t : Nat) (ds : List Nat) :=
  (ds.map (fun d => if t ≤ d then 1 else 0)).sum

def faces := [1,2,3,4,5,6]
def beginnings (ds : List Nat) := (List.range (ds.length+1)).map (fun n => ds.take n)

theorem list_die {d} : die d ↔ d ∈ faces := by simp [die,faces]; omega

theorem numerical : ∀ t ∈ faces, ∀ d ∈ faces, ∀ p ∈ List.range 26, 0 < p →
    piece t (p-d) + (if t ≤ d then 1 else 0) ≤ piece t p ∧
    (d=t → piece t p=piece t (p-d)+1) := by decide +kernel

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 2048 in
theorem short : ∀ d ∈ faces, ∀ e ∈ faces, ∀ a ∈ orders d e, ∀ s ∈ beginnings a,
    s.length < a.length → ∀ c ∈ orders d e, ∀ u ∈ beginnings c,
    s.length ≤ u.length → (u.length=1 → s.length=1 → s.headD 0 ≤ u.headD 0) →
    ∃ t ∈ faces, (∀ x ∈ s, x=t) ∧ s.length ≤ countBig t u := by decide +kernel

variable {a : Side} {b z : Board} {t n d e : Nat} {ds : List Nat} {tr : Path}

theorem no_work (s : Side) (t : Nat) : load t s=0 ↔ ¬active s := by
  induction s with
  | nil => simp [load,active]
  | cons p s ih =>
    have ac : active (p::s) ↔ 0 < p ∨ active s := by simp [active]
    change piece t p + load t s = 0 ↔ _
    rw [ac]
    by_cases e : p=0
    · subst p; simp [piece,ih]
    · have pos : 0 < p := by omega
      simp [piece,e,pos]

theorem zeros (h : ¬active a) : a=List.replicate a.length 0 := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    have z : p=0 := Nat.eq_zero_of_not_pos fun pos => h ⟨_,List.mem_cons_self,pos⟩
    have q := ih (fun ⟨r,m,y⟩ => h ⟨r,List.mem_cons_of_mem _ m,y⟩)
    rw [List.length_cons,List.replicate_succ,z]
    exact congrArg (0 :: ·) q

theorem faces_used (h : Prefix b ds tr z) :
    tr.map Prod.fst ∈ beginnings ds := by
  have eq : tr.map Prod.fst = ds.take tr.length := by
    induction h with
    | nil => simp
    | more _ _ ih => simp [ih]
  exact List.mem_map.mpr ⟨tr.length,List.mem_range.mpr (Nat.lt_succ_of_le (enough h)),eq.symm⟩

theorem credits (h : Prefix b ds tr z) (sep : apart b) (ht : t ∈ faces) :
    load t z.1 + countBig t (tr.map Prod.fst) ≤ load t b.1 ∧
    ((∀ x ∈ tr.map Prod.fst, x=t) → load t b.1=load t z.1+tr.length) := by
  induction h with
  | nil => simp [countBig]
  | @more b d p ds tr z a _ ih =>
    have k := ih (stays sep a)
    have hp := a.2.2.1
    have s := erase_sum (piece t) hp
    have v := numerical t ht d (list_die.mp ⟨a.1,a.2.1⟩) p
      (List.mem_range.mpr (Nat.lt_succ_of_le a.2.2.2.2.1)) a.2.2.2.1
    rw [no_hit sep a] at k
    simp only [List.map_cons,Prod.fst, List.length_cons,advance,load,countBig,List.sum_cons] at k ⊢
    refine ⟨by omega,?_⟩
    intro same
    have eq : d=t := same _ List.mem_cons_self
    have r := k.2 (fun x hx => same x (List.mem_cons_of_mem _ hx))
    have y := v.2 eq
    omega

theorem head (tr : Path) :
    (tr.map Prod.fst).headD 0=(tr.headD (0,0)).1 := by cases tr <;> rfl

theorem finishes {r : Result} (v : Valid n b) (sep : apart b)
    (hd : die d) (he : die e) (mem : ds ∈ orders d e)
    (pr : Prefix b ds tr z) (off : ¬active z.1) (early : tr.length < ds.length)
    (m : r ∈ moves b d e) : r.2=z := by
  obtain ⟨⟨ds',md,p⟩,all⟩ := (moves_iff _ _ _ _).mp m
  obtain ⟨l,h⟩ := all (tr,z) ⟨ds,mem,pr⟩
  change tr.length ≤ _ at l
  have h' : r.1.length=1 → tr.length=1 → (tr.headD (0,0)).1 ≤ (r.1.headD (0,0)).1 := h
  obtain ⟨t,ht,same,big⟩ := short d (list_die.mp hd) e (list_die.mp he) ds mem
    _ (faces_used pr) (by simpa using early) ds' md _ (faces_used p)
    (by simpa using l) (by simpa only [List.length_map,head] using h')
  rw [List.length_map] at big
  have first := (credits pr sep ht).2 same
  have second := (credits p sep ht).1
  have end1 := (no_work _ t).mpr off
  have end2 := (no_work r.2.1 t).mp (by omega)
  refine Prod.ext ?_ ((continuation p sep).2.trans (continuation pr sep).2.symm)
  rw [zeros end2,zeros off,(prefix_valid p v).1,(prefix_valid pr v).1]

#print axioms finishes
end DoubleSix.Rules.Race
