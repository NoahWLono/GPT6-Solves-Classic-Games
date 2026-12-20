import DoubleSix.CenterMetric

/-! The test uses just the centered right at every pre-roll state.
Quantification over all boards matters for the reverse implication. -/
namespace DoubleSix.Center
open Full Unlimited Cash.Pivot.Whole Filter Topology
noncomputable section

def stableCenters (j : Bool) :=
  ∀ s, ∃ z, Tendsto (fun n => start j n s) atTop (𝓝 z)

theorem glue {j : Bool} (he : limit j false = limit j true) {x : Node → ℝ} (h : F j x = x)
    (choose : ∀ s, ∃ b, endQuote j b s = taker x s) :
    sectionAt x none = limit j false := by
  have e (b : Bool) : limit j b = limit j false := by cases b; rfl;exact he.symm
  have fix : Arena.T _ (before j (taker x)) (limit j false) = limit j false := by
    funext s
    obtain ⟨b,t⟩ := choose s
    rw [eval,← t,← e b]
    exact fixes _ _ _
  rw [first_price h]
  exact (Arena.unique _ _).unique (Arena.equation _ _) fix

theorem same_center (j : Bool) (c : stableCenters j) :
    sectionAt (original j).low none = sectionAt (original j).high none := by
  have h : limit j false = limit j true := funext fun s => (converges j s).mp (c s)
  have l : sectionAt (original j).low none = limit j false := by
    apply glue h (original j).least.1
    rintro ⟨r,p,t⟩
    exact ⟨!p,by cases p <;> rfl⟩
  have u : sectionAt (original j).high none = limit j false := by
    apply glue h (original j).greatest.1
    rintro ⟨r,p,t⟩
    exact ⟨p,by cases p <;> simp [endQuote,finalOwner,taker,Cash.signed,ref]⟩
  exact l.trans u.symm

theorem test : CapParity.unique false ↔ stableCenters false := by
  constructor
  · intro h s
    obtain ⟨x,t⟩ := h.exists
    exact ⟨x (center s), (tendsto_pi_nhds.mp (CapParity.converges h t) (center s)).congr
      (fun n => (agreement false n s).symm)⟩
  intro c
  have eq := congrArg expand (same_center false c)
  rw [recover (original false).least.1,recover (original false).greatest.1] at eq
  refine ⟨(original false).low,(original false).least.1,?_⟩
  intro x h
  exact le_antisymm (((original false).greatest.2 h).trans_eq eq.symm)
    ((original false).least.2 h)

theorem shared_unique {j : Bool} (u : CapParity.unique j) (k : Bool) : CapParity.unique k := by
  obtain ⟨a,b,h⟩ := normalized_extrema j
  obtain ⟨l,r,w⟩ := normalized_extrema k
  have order : r ≤ l := by
    refine CapParity.determine w.highEq w.lowEq ?_
    intro s
    have live : (afterTake s).2.2 ≠ none := by simp [afterTake]
    rw [PriceBook.owned_limits _ _ _ w.upper h.upper _ live,
      PriceBook.owned_limits _ _ _ w.lower h.lower _ live,
      u.unique h.lowEq h.highEq]
  refine ⟨l,w.lowEq,?_⟩
  intro x h
  have o := w.covers x (fun s => (abs_le.mp (Cash.Board.box h s)).1)
    (fun s => (abs_le.mp (Cash.Board.box h s)).2) h
  exact le_antisymm (o.2.trans order) o.1

theorem centered_criterion (j : Bool) :
    (∀ t, Cash.Board.Phase j t → Cash.Entry.saddle (Cash.Board.table j) t) ↔
      stableCenters false := by
  rw [Cash.Board.all_converge,← CapParity.test,← test]
  exact ⟨fun h => shared_unique h false,fun h => shared_unique h j⟩

#print axioms same_center
#print axioms test
#print axioms centered_criterion
end
end DoubleSix.Center
