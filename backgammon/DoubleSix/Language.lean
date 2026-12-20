import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-! Enumerative coding of static positions. At a cut between points
we keep the checker budgets, whether both home boards can still be closed,
and whether a required witness for the previous turn is still missing. -/
namespace DoubleSix.Static

structure State where
  x : ℕ
  y : ℕ
  closed : Bool
  waiting : Bool
  deriving DecidableEq

abbrev Cell := ℕ × ℕ
abbrev Word := List Cell
def root (n : ℕ) : State := ⟨n,n,true,false⟩
def recent (n : ℕ) : State := ⟨n,n,true,true⟩

def lines (s : State) : List Cell :=
  (List.range (s.x+1)).map (·,0) ++ (List.range s.y).map (fun j => (0,j+1))

def cut (p : ℕ) (s : State) (a : Cell) : State :=
  ⟨s.x-a.1,s.y-a.2,s.closed && decide ((p ≤ 6 → 2 ≤ a.1) ∧ (19 ≤ p → 2 ≤ a.2)),
   s.waiting && decide (p ≤ 6 → a.1 < 2 ∧ a.2 = 0)⟩

def bars (n : ℕ) (s : State) : List Cell :=
  ((List.range (s.x+1)).flatMap (fun i => (List.range (s.y+1)).map (i,·))).filter fun a =>
    decide ((s.x<n ∨ 0<a.1) ∧ (s.y<n ∨ 0<a.2) ∧ ¬(s.closed ∧ 0<a.1 ∧ 0<a.2) ∧
      ¬(s.waiting ∧ 0<a.2))

theorem mem_lines {s : State} {a : Cell} :
    a ∈ lines s ↔ a.1 ≤ s.x ∧ a.2 ≤ s.y ∧ (a.1=0 ∨ a.2=0) := by
  rcases a with ⟨i,j⟩
  simp only [lines,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro (⟨k,h,rfl,rfl⟩|⟨k,h,rfl,rfl⟩) <;> omega
  · rintro ⟨u,v,g⟩
    by_cases z : j = 0
    · exact .inl ⟨i,by omega,rfl,z.symm⟩
    · exact .inr ⟨j-1,by omega,by omega,by omega⟩

theorem mem_bars {n : ℕ} {s : State} {a : Cell} :
    a ∈ bars n s ↔ a.1 ≤ s.x ∧ a.2 ≤ s.y ∧
    (s.x<n ∨ 0<a.1) ∧ (s.y<n ∨ 0<a.2) ∧ ¬(s.closed ∧ 0<a.1 ∧ 0<a.2) ∧
      ¬(s.waiting ∧ 0<a.2) := by
  have eq : a ∈ ((List.range (s.x+1)).flatMap fun i =>
      (List.range (s.y+1)).map (i,·)) ↔ a.1 ≤ s.x ∧ a.2 ≤ s.y := by
    rcases a with ⟨i,j⟩
    simp [Nat.lt_succ_iff]
  rw [bars,List.mem_filter,eq,decide_eq_true_eq,and_assoc]

theorem lines_nodup (s : State) : (lines s).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map ?_,List.nodup_range.map ?_,?_⟩
  · intro i j h; exact (Prod.mk.inj h).1
  · intro i j h; exact Nat.succ.inj (Prod.mk.inj h).2
  · intro a h e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,t⟩ := List.mem_map.mp e
    exact Nat.succ_ne_zero _ (Prod.mk.inj t).2

theorem bars_nodup (n : ℕ) (s : State) : (bars n s).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),?_⟩
  apply List.nodup_range.imp
  intro i j ne a h e
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,_,t⟩ := List.mem_map.mp e
  exact ne (Prod.mk.inj t).1.symm

def words (n : ℕ) : ℕ → State → List Word
| 0, s => (bars n s).map fun a => [a]
| p+1, s => (lines s).flatMap fun a => (words n p (cut (p+1) s a)).map (a :: ·)

def total (n : ℕ) : ℕ → State → ℕ
| 0, s => (bars n s).length
| p+1, s => ((lines s).map fun a => total n p (cut (p+1) s a)).sum

theorem distinct (n p : ℕ) (s : State) : (words n p s).Nodup := by
  induction p generalizing s with
  | zero => exact (bars_nodup n s).map (fun _ _ h => (List.cons.inj h).1)
  | succ p ih =>
    rw [words,List.nodup_flatMap]
    refine ⟨fun a _ => (ih _).map (fun _ _ h => (List.cons.inj h).2),?_⟩
    apply (lines_nodup s).imp
    intro a b ne l h e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,t⟩ := List.mem_map.mp e
    exact ne (List.cons.inj t).1.symm

theorem length_words (n p : ℕ) (s : State) : (words n p s).length = total n p s := by
  induction p generalizing s with
  | zero => simp [words,total]
  | succ p ih => simp [words,total,List.length_flatMap,Function.comp_def,ih]

theorem mem_next {n p : ℕ} {s : State} {a : Cell} {l : Word} :
    a::l ∈ words n (p+1) s ↔ a ∈ lines s ∧ l ∈ words n p (cut (p+1) s a) := by
  simp [words]

#print axioms distinct
#print axioms length_words

def checkLine (n : ℕ) (f g : State → ℕ) (x : ℕ) : Bool :=
  (List.range (n+1)).all fun y =>
    (f ⟨x,y,false,false⟩ == g ⟨x,y,false,false⟩) &&
    (f ⟨x,y,true,false⟩ == g ⟨x,y,true,false⟩) &&
    (f ⟨x,y,false,true⟩ == g ⟨x,y,false,true⟩) &&
    (f ⟨x,y,true,true⟩ == g ⟨x,y,true,true⟩)

def same (n : ℕ) (f g : State → ℕ) : Bool :=
  (List.range (n+1)).all (checkLine n f g)

/-- Keep measured resource usage bounded by certifying one row per proof. -/
def passed (h : ℕ → Bool) : List ℕ → Prop
| [] => True
| x::xs => h x ∧ passed h xs

theorem combine {n : ℕ} {f g : State → ℕ}
    (h : passed (checkLine n f g) (List.range (n+1))) : same n f g := by
  unfold same
  generalize List.range (n+1) = l at *
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem same_sound {n : ℕ} {f g : State → ℕ} (h : same n f g) (s : State)
    (x : s.x ≤ n) (y : s.y ≤ n) : f s = g s := by
  rcases s with ⟨i,j,b,c⟩
  simp only [same,checkLine,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.and_eq_true,beq_iff_eq] at h
  have t := h i x j y
  cases c <;> cases b
  · exact t.1.1.1
  · exact t.1.1.2
  · exact t.1.2
  · exact t.2

def level (p : ℕ) (f : State → ℕ) (s : State) : ℕ :=
  ((lines s).map fun a => f (cut p s a)).sum

def correct (n p : ℕ) (f : State → ℕ) : Prop :=
  ∀ s : State, s.x ≤ n → s.y ≤ n → total n p s = f s

theorem initial {n : ℕ} (f : State → ℕ) (h : same n (fun s => (bars n s).length) f) :
    correct n 0 f := fun s x y => same_sound h s x y

theorem advance {n p : ℕ} {f : State → ℕ} (g : State → ℕ)
    (prev : correct n p f) (h : same n (level (p+1) f) g) : correct n (p+1) g := by
  intro s x y
  rw [← same_sound h s x y,total,level]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact prev _ ((Nat.sub_le _ _).trans x) ((Nat.sub_le _ _).trans y)

def lookup (f : ℕ → ℕ) (s : State) : ℕ :=
  (f s.x >>> (65*(4*s.y+2*s.waiting.toNat+s.closed.toNat))) % 2^65

end DoubleSix.Static
