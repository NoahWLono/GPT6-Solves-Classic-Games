import DoubleSix.ParallelReplay

/-! Compose checked menus of single dice, including the absorbing
empty side. The previous theorem on separated play handles the quota. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race
open DoubleSix.Bear (rolls dice)

structure Steps where
  n : Nat
  side : Nat → Side
  edge : Nat → Nat → List Nat
  insert : Nat → Nat → Nat

namespace Steps
variable (w : Steps)

def route (i : Nat) : List Nat → List Nat
  | [] => [i]
  | d::ds => ((w.edge i d).flatMap (fun k => route k ds)).dedup

def chart : Chart where
  side := w.side
  menu i r := ((orders r.1 r.2).flatMap (w.route i)).dedup

def local_check (i : Nat) := Repr w.chart (w.side i) i ∧
  ∀ d ∈ dice, (∀ z ∈ run (w.side i) [d], ∃ k ∈ w.edge i d, Repr w.chart z k) ∧
    (∀ k ∈ w.edge i d, k < w.n+1 ∧ ∃ z ∈ run (w.side i) [d], Repr w.chart z k)

instance (i : Nat) : Decidable (w.local_check i) := by unfold local_check; infer_instance

variable {w} {i k d : Nat} {a x : Side} {ds : List Nat}

theorem ended (e : ¬active a) : x ∈ run a ds ↔ x=a := by
  cases ds with
  | nil => simp [run]
  | cons d ds =>
    rw [run_cons]
    exact ⟨fun h => h.elim And.left (fun ⟨p,u,_⟩ => (e ⟨p,u.1,u.2.1⟩).elim),
      fun h => .inl ⟨h,e⟩⟩

theorem decompose : x ∈ run a (d::ds) ↔ ∃ y ∈ run a [d], x ∈ run y ds := by
  constructor
  · intro m
    rcases run_cons.mp m with ⟨rfl,z⟩|⟨p,g,h⟩
    · exact ⟨x,run_cons.mpr (.inl ⟨rfl,z⟩),(ended z).mpr rfl⟩
    exact ⟨_,run_cons.mpr (.inr ⟨p,g,by simp [run]⟩),h⟩
  rintro ⟨y,m,t⟩
  rcases run_cons.mp m with ⟨rfl,z⟩|⟨p,g,h⟩
  · exact run_cons.mpr (.inl ⟨(ended z).mp t,z⟩)
  simp [run] at h
  exact run_cons.mpr (.inr ⟨p,g,h ▸ t⟩)

theorem paths (h : ∀ i < w.n+1, w.local_check i) (e : ∀ d ∈ ds, d ∈ dice)
    (a : i < w.n+1) :
    (∀ z ∈ run (w.side i) ds, ∃ k ∈ w.route i ds, Repr w.chart z k) ∧
    (∀ k ∈ w.route i ds, k < w.n+1 ∧ ∃ z ∈ run (w.side i) ds, Repr w.chart z k) := by
  induction ds generalizing i with
  | nil =>
    simp only [run,route,List.mem_singleton,forall_eq,exists_eq_left]
    exact ⟨(h i a).1,a,(h i a).1⟩
  | cons d ds ih =>
    have t := (h i a).2 d (e d List.mem_cons_self)
    simp only [route,List.mem_dedup]
    constructor
    · intro z hz
      obtain ⟨y,m,v⟩ := decompose.mp hz
      obtain ⟨b,u,r⟩ := t.1 y m
      obtain ⟨p,s,q⟩ := r.1.trace v
      obtain ⟨k,l,o⟩ := (ih (fun x hx => e x (List.mem_cons_of_mem d hx)) (t.2 b u).1).1 p s
      exact ⟨k,List.mem_flatMap.mpr ⟨b,u,l⟩,Repr.of_same q o⟩
    intro k hk
    obtain ⟨b,u,l⟩ := List.mem_flatMap.mp hk
    obtain ⟨ab,y,m,r⟩ := t.2 b u
    obtain ⟨ak,p,s,o⟩ := (ih (fun x hx => e x (List.mem_cons_of_mem d hx)) ab).2 k l
    obtain ⟨z,v,q⟩ := r.1.symm.trace s
    exact ⟨ak,z,decompose.mpr ⟨y,m,v⟩,Repr.of_same q.symm o⟩

theorem legal (h : ∀ i < w.n+1, w.local_check i) (a : i < w.n+1) (r : Roll) (hr : r ∈ rolls) :
    Covers w.chart i r ∧ ∀ k ∈ w.chart.menu i r, k < w.n+1 := by
  have both : ∀ ds ∈ orders r.1 r.2, ∀ d ∈ ds, d ∈ dice := by
    have ⟨d,e⟩ := pips r hr
    have x := digit d.1 d.2
    have y := digit e.1 e.2
    intro ds hs t ht
    unfold orders at hs
    split at hs <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    · subst ds
      simp at ht; subst t; exact x
    rcases hs with rfl|rfl <;> simp at ht <;> rcases ht with rfl|rfl <;> assumption
  have prev : ∀ k ∈ w.chart.menu i r, k < w.n+1 ∧
      ∃ z ∈ ends (w.side i) r.1 r.2, Repr w.chart z k := by
    intro k hk
    obtain ⟨ds,e,t⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hk)
    obtain ⟨ak,z,l,o⟩ := (paths h (both ds e) a).2 k t
    exact ⟨ak,z,List.mem_flatMap.mpr ⟨ds,e,l⟩,o⟩
  refine ⟨⟨?_,fun k hk => (prev k hk).2⟩, fun k hk => (prev k hk).1⟩
  intro z hz
  obtain ⟨ds,e,t⟩ := List.mem_flatMap.mp hz
  obtain ⟨k,l,o⟩ := (paths h (both ds e) a).1 z t
  exact ⟨k,List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨ds,e,l⟩),o⟩

#print axioms legal
end Steps
end DoubleSix.Endgame
