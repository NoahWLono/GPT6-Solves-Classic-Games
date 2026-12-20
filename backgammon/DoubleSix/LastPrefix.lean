import DoubleSix.LastInput
import DoubleSix.Relabel
namespace DoubleSix.Last
open Rules Money

/-- Fast replay for a trace using every die or a blocked double on the bar.
This is a sufficient certificate, not a replacement move generator. -/
def allSteps (b : Board) : Path → Bool
| [] => true
| (d,p)::tr => decide (Allows b d p) && allSteps (applyStep b d p) tr

theorem checked {b : Board} {tr : Path} (h : allSteps b tr = true) :
    Prefix b (tr.map Prod.fst) tr (play b tr) := by
  induction tr generalizing b with
  | nil => exact .nil _ _
  | cons a l ih =>
    rcases a with ⟨d,p⟩
    simp only [allSteps,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .more h.1 (ih h.2)

def ok (b : Board) (d e : Nat) (tr : Path) :=
  (decide (tr.map Prod.fst ∈ orders d e) && allSteps b tr) ||
  decide (tr=[] ∧ d=e ∧ 25 ∈ b.1 ∧ ¬Allows b d 25)

theorem ok_turn {b d e tr} (h : ok b d e tr = true) : (tr,play b tr) ∈ moves b d e := by
  simp only [ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with good|⟨rfl,rfl,bar,no⟩
  · exact maximal good.1 (checked good.2) (List.length_map _).symm
  · refine (moves_iff _ _ _ _).mpr ⟨⟨[d,d,d,d],by simp [orders],.nil _ _⟩,?_⟩
    rintro ⟨t,z⟩ ⟨xs,hx,hg⟩
    simp [orders] at hx
    subst xs
    change Prefix _ _ t z at hg
    cases hg with
    | nil => simp [noWorse]
    | @more p _ _ _ _ _ a _ =>
      have eq := (reentry a bar).1
      exact False.elim (no (eq ▸ a))

def replay (b : Board) : List ((Nat × Nat) × Path) → Option Board
| [] => some b
| ((d,e),tr)::tl =>
  if decide (1 ≤ d ∧ d ≤ 6 ∧ 1 ≤ e ∧ e ≤ 6 ∧
     (∃ x ∈ b.1, 0 < x) ∧ ∃ x ∈ b.2, 0 < x) && ok b d e tr
  then replay (play b tr).swap tl
  else none

theorem replay_reach {b z : Board} {l} (h : replay b l = some z) : Reach b z := by
  induction l generalizing b with
  | nil => simp [replay] at h; subst z; exact .refl _
  | cons item l ih =>
    rcases item with ⟨⟨d,e⟩,tr⟩
    simp only [replay] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      obtain ⟨⟨p,q,r,v,_⟩,u⟩ := hs
      exact .step ⟨p,q,r,v⟩ (ok_turn u) (ih h)
    · contradiction

def target : Board := (25::List.replicate 14 0,List.replicate 14 0 ++ [6])

theorem opening : seed.length = 32 ∧ seed.head? = some ((6,5),[(6,24),(5,18)]) :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem verified_seed : replay (start,start) seed = some target := by decide +kernel

theorem accessible : Reach (start,start) target := replay_reach verified_seed

theorem reorder : Perm target (25::List.replicate 14 0,6::List.replicate 14 0) := by
  exact ⟨List.Perm.refl _,List.perm_append_singleton _ _⟩

#print axioms accessible
end DoubleSix.Last
