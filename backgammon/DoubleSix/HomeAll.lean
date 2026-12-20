import DoubleSix.HomeProof

/-! Coverage, including arbitrary reorderings and the full complement
of borne-off checkers. Verification can proceed in blocks of sides. -/
namespace DoubleSix.Endgame
open DoubleSix.Full DoubleSix.Rules DoubleSix.Rules.Race
open DoubleSix.Bear (rolls dice)

def pool : Nat → List Side
| 0 => [[]]
| n+1 => [] :: dice.flatMap (fun d => (pool n).map (d :: ·))

def Home (n : Nat) (s : Side) := (∀ d ∈ s, d ≤ 6) ∧ (thin s).length ≤ n

variable {n d i j a t u : Nat} {w : Book} {s : Side}

theorem digit (p : 0 < d) (h : d ≤ 6) : d ∈ dice := by
  simp [dice]
  omega

theorem in_pool (h : s.length ≤ n) (p : ∀ d ∈ s, 0 < d ∧ d ≤ 6) : s ∈ pool n := by
  induction n generalizing s with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    simp [pool,e]
  | succ n ih =>
    cases s with
    | nil => exact List.mem_cons_self
    | cons d s =>
      have e := p d List.mem_cons_self
      have f := ih (s:=s) (by simp at h; omega)
        (fun k m => p k (List.mem_cons_of_mem _ m))
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,digit e.1 e.2,
        List.mem_map.mpr ⟨s,f,rfl⟩⟩)

namespace Book

def spans (w : Book) (n : Nat) := ∀ s ∈ pool n, s ≠ [] →
  ∃ i ∈ List.range w.count, 0 < i ∧ Same s (w.side i)
instance (w n) : Decidable (spans w n) := by unfold spans; infer_instance

def row (w : Book) (i : Nat) := (∀ r ∈ rolls, Covers w.toChart i r) ∧
  ∀ j < w.count, (0 < i → 0 < j → w.known i j) ∧ (w.known i j → w.correct i j)
instance (w i) : Decidable (row w i) := by unfold row; infer_instance

def segment (w : Book) (a t : Nat) := ∀ i < t, row w (a+i)
instance (w a t) : Decidable (segment w a t) := by unfold segment; infer_instance

theorem segment.append (f : w.segment a t) (g : w.segment (a+t) u) :
    w.segment a (t+u) := by
  intro x hx
  by_cases lt : x < t
  · exact f x lt
  have h := g (x-t) (by omega)
  rwa [show a+t+(x-t)=a+x by omega] at h

theorem found (h : w.spans n) (e : Home n s) (l : active s) :
    ∃ i, i < w.count ∧ 0 < i ∧ Repr w.toChart s i := by
  have p : thin s ∈ pool n := by
    apply in_pool e.2
    intro d hd
    obtain ⟨m,r⟩ := List.mem_filter.mp hd
    exact ⟨of_decide_eq_true r,e.1 d m⟩
  have nz : thin s ≠ [] := by
    obtain ⟨d,m,v⟩ := l
    have t : d ∈ thin s := List.mem_filter.mpr ⟨m,decide_eq_true v⟩
    intro a; rw [a] at t; contradiction
  obtain ⟨i,t,m,v⟩ := h _ p nz
  have same : Same s (thin s) := by simp [Same,thin,List.filter_filter]
  exact ⟨i,List.mem_range.mp t,m,same.trans v,
    ⟨fun q => by omega,fun q => (q l).elim⟩⟩

theorem replay (g : w.segment 0 w.count) (pos : 0 < w.h) : w.Check := by
  have h : ∀ i < w.count, w.row i := by simpa [segment] using g
  exact ⟨pos,fun i l => (h i l).1,fun i j v => ((h i v.1).2 j v.2.1).2 v⟩

theorem all_pairs (g : w.segment 0 w.count) (pos : 0 < w.h) (has : w.spans n)
    {e : Nat} (cube : 0 < e) (b : Position) (x : Home n b.val.1) (y : Home n b.val.2)
    (off : Late.Off b.val) :
    ∃ i j, w.known i j ∧ At w.toChart b i j ∧ w.ResultAt cube b i j := by
  obtain ⟨i,hi,pi,fi⟩ := found has x (Classical.byContradiction (fun f => b.property.2.2 (.inl f)))
  obtain ⟨j,hj,pj,fj⟩ := found has y (other_live b)
  have h : w.row i := by simpa using g i hi
  have v := (h.2 j hj).1 pi pj
  have a : At w.toChart b i j := by
    refine ⟨?_,off,fi,fj⟩
    intro d hd k hk
    have := x.1 d hd
    have := y.1 k hk
    omega
  exact ⟨i,j,v,a,sound cube (replay g pos) v a⟩

#print axioms all_pairs
end Book
end DoubleSix.Endgame
