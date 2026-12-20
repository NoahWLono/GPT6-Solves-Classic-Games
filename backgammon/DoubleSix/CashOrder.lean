import DoubleSix.Canonical

/-! Relabeling the checkers leaves the entire ordered list of legal
traces unchanged, including duplicates and the order of tie breaks.
Only the checker labels on the resulting boards can differ. -/
namespace DoubleSix.Canonical
open DoubleSix.Rules

def label (t : Result) : Result := (t.1,board t.2)

theorem equal_board {a b : Board} : board a = board b ↔ Perm a b := by
  simp only [board,Prod.mk.injEq,sort_unique,Perm]

theorem ordered_paths {a b : Board} (h : Perm a b) (ds : List ℕ) :
    (paths a ds).map label = (paths b ds).map label := by
  induction ds generalizing a b with
  | nil => simp [paths,label,equal_board.mpr h]
  | cons d ds ih =>
    rw [paths,paths,List.map_cons,List.map_cons,List.map_flatMap,List.map_flatMap]
    have eq : ((List.range 26).filter fun p => decide (Allows a d p)) =
        ((List.range 26).filter fun p => decide (Allows b d p)) :=
      List.filter_congr fun p _ => by simp only [allows_perm h]
    rw [eq]
    congr 1
    · exact Prod.ext rfl (equal_board.mpr h)
    apply List.flatMap_congr
    intro p _
    let prepend := fun r : Result => ((d,p)::r.1,r.2)
    have move (ts : List Result) : (ts.map prepend).map label = (ts.map label).map prepend := by
      rw [List.map_map,List.map_map]
      rfl
    exact (move _).trans ((congrArg (List.map prepend) (ih (step_perm h d p))).trans
      (move _).symm)

def maximal (l : List Result) :=
  l.filter fun r => l.all fun t => decide (noWorse r.1 t.1)

theorem keep (l : List Result) : (maximal l).map label = maximal (l.map label) := by
  rw [maximal,maximal,List.filter_map]
  simp only [List.all_map,Function.comp_def,label]

theorem ordered_moves {a b : Board} (h : Perm a b) (d e : ℕ) :
    (moves a d e).map label = (moves b d e).map label := by
  change (maximal _).map label = (maximal _).map label
  rw [keep,keep,List.map_flatMap,List.map_flatMap]
  exact congrArg maximal (List.flatMap_congr fun ds _ => ordered_paths h ds)

section
variable {X Y Z : Type} {l r : List X} {g : X → Y}

theorem same_map (eq : l.map g = r.map g)
    (u : {x // x ∈ l} → Z) (v : {x // x ∈ r} → Z)
    (same : ∀ x y, g x.val = g y.val → u x = v y) :
    l.attach.map u = r.attach.map v := by
  apply List.ext_getElem
  · simpa only [List.length_map,List.length_attach] using congrArg List.length eq
  intro i il ir
  rw [List.getElem_map,List.getElem_map]
  apply same
  simp only [List.length_map,List.length_attach] at il ir
  simp only [List.getElem_attach]
  have h : (l.map g)[i]'(by simpa using il) = (r.map g)[i]'(by simpa using ir) := by
    simp only [eq]
  rw [List.getElem_map,List.getElem_map] at h
  exact h

theorem same_head (eq : l.map g = r.map g) (hl : l ≠ []) (hr : r ≠ []) :
    g (l.head hl) = g (r.head hr) := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases r with
    | nil => contradiction
    | cons y ys => exact (List.cons.inj eq).1
end

#print axioms ordered_moves
end DoubleSix.Canonical
