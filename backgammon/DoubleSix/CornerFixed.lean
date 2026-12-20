import DoubleSix.CornerPrices

/-! The two extremal signed candidates. A fixed candidate gives an
upper bound on the earnings of every safe controller in these signs. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section

def table (i : Bool) (s : Key) : ℝ :=
  let own := s.2.1 = i
  let b := s.2.2
  match s.1 with
  | barOne | barTwo => if own then (if b then 1/7 else 1/28)
      else (if b then -2/7 else -1/7)
  | ace => if own then 1 else -1
  | deuce =>
    let u : ℝ := if b then 1 else 1/2
    if own then u else -u

set_option maxHeartbeats 3000000 in
theorem fixed (i : Bool) : step turn i (table i) = table i := by
  funext s
  rcases s with ⟨s,p,b⟩
  rw [formula]
  cases s <;> cases p <;> cases b <;> cases i <;>
    norm_num [equation,price,edge,best,table,signed]

theorem box (i : Bool) (s : Key) : |table i s| ≤ 3 := by
  rcases s with ⟨s,p,b⟩
  cases s <;> cases p <;> cases b <;> cases i <;>
    norm_num [table,abs_le]

theorem ceiling {i : Bool} {X : Type} {σ : Actor Key X} {s : Key} {c : X} {z : ℝ}
    (h : Entry.Security turn i σ (turn s) c z) : z ≤ table i s := by
  have e := (h.2 (oppose i (table i)) ()).trans (Entry.fixed_ceiling legal_game
    (fixed i) (fun u => (abs_le.mp (box i u)).1) h.1)
  exact e.trans_eq (congrFun (fixed i) s)

theorem gap (s : Place) (h : s=barOne ∨ s=barTwo) (p b : Bool) :
    table false (s,p,b) < -table true (s,p,b) := by
  rcases h with rfl|rfl <;> cases p <;> cases b <;> norm_num [table]

theorem no_saddle (s : Place) (h : s=barOne ∨ s=barTwo) (p b : Bool) :
    ¬ Entry.saddle turn (turn (s,p,b)) := by
  rintro ⟨v,X,Y,σ,τ,c,d,l,u⟩
  exact (not_le.mpr (gap s h p b)) ((neg_le.mp (ceiling u)).trans (ceiling l))

#print axioms fixed
#print axioms no_saddle
end
end DoubleSix.Reduced.Corner
