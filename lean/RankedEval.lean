import Retrograde

namespace ClassicGames.Retrograde

variable {State : Type}

def rankEval (g : Arena State) (rank : State → Nat)
    (descending : ∀ s t, t ∈ g.moves s → rank t < rank s) (s : State) : Value :=
  match g.terminal s with
  | some v => v
  | none =>
    let values := (g.moves s).attach.map fun t => rankEval g rank descending t.val
    if values.any (fun v => decide (v = .loss)) then .win
    else if values.all (fun v => decide (v = .win)) then .loss else .draw
termination_by rank s
decreasing_by exact descending s t.val t.property

def chooseSummary (values : List Value) : Value :=
  if values.any (fun v => decide (v = .loss)) then .win
  else if values.all (fun v => decide (v = .win)) then .loss else .draw

theorem rankEval_nonterminal (g : Arena State) (rank : State → Nat)
    (descending : ∀ s t, t ∈ g.moves s → rank t < rank s) (s : State)
    (h : g.terminal s = none) :
    rankEval g rank descending s = chooseSummary ((g.moves s).map (rankEval g rank descending)) := by
  rw [rankEval]
  simp [h, chooseSummary]

theorem summaryWin (values : List Value) :
    chooseSummary values = .win ↔ .loss ∈ values := by
  unfold chooseSummary
  by_cases hb : values.any (fun v => decide (v = .loss)) = true
  · have hm : Value.loss ∈ values := by simpa [List.any_eq_true] using hb
    simp [hb, hm]
  · have hm : Value.loss ∉ values := by simpa [List.any_eq_true] using hb
    simp [hb, hm]
    split <;> simp

theorem summaryLoss (values : List Value) :
    chooseSummary values = .loss ↔ ∀ v, v ∈ values → v = .win := by
  unfold chooseSummary
  by_cases hb : values.any (fun v => decide (v = .loss)) = true
  · have hm : Value.loss ∈ values := by simpa [List.any_eq_true] using hb
    simp [hb]
    exact ⟨.loss, hm, by decide⟩
  · simp [hb, List.all_eq_true]

theorem summaryDraw (values : List Value) (h : chooseSummary values = .draw) :
    .draw ∈ values ∧ .loss ∉ values := by
  have hnL : Value.loss ∉ values := by
    intro hl
    have hw := (summaryWin values).2 hl
    rw [h] at hw
    contradiction
  refine ⟨?_, hnL⟩
  by_cases hb : values.any (fun v => decide (v = .draw)) = true
  · simpa [List.any_eq_true] using hb
  · have hd : Value.draw ∉ values := by simpa [List.any_eq_true] using hb
    have hl := (summaryLoss values).2 (by
      intro v hm
      cases v with
      | win => rfl
      | loss => exact False.elim (hnL hm)
      | draw => exact False.elim (hd hm))
    rw [h] at hl
    contradiction

theorem rankEval_valid (g : Arena State) (rank : State → Nat)
    (descending : ∀ s t, t ∈ g.moves s → rank t < rank s) :
    Valid g ⟨rankEval g rank descending, rank⟩ := by
  let value := rankEval g rank descending
  constructor
  · intro s v ht
    change rankEval g rank descending s = v
    rw [rankEval]
    simp [ht]
  · intro s hnt hl
    have hh := rankEval_nonterminal g rank descending s hnt
    change rankEval g rank descending s = .win at hl
    have hm := (summaryWin _).1 (hh.symm.trans hl)
    obtain ⟨t, ht, hval⟩ := List.mem_map.mp hm
    exact ⟨t, ht, hval, descending s t ht⟩
  · intro s hnt hl t ht
    have hh := rankEval_nonterminal g rank descending s hnt
    change rankEval g rank descending s = .loss at hl
    exact ⟨(summaryLoss _).1 (hh.symm.trans hl) (value t)
      (List.mem_map.mpr ⟨t, ht, rfl⟩), descending s t ht⟩
  · intro s hnt hl
    have hh := rankEval_nonterminal g rank descending s hnt
    change rankEval g rank descending s = .draw at hl
    obtain ⟨hd, hn⟩ := summaryDraw _ (hh.symm.trans hl)
    obtain ⟨t, ht, hv⟩ := List.mem_map.mp hd
    refine ⟨⟨t, ht, hv⟩, ?_⟩
    intro u hu hbad
    exact hn (List.mem_map.mpr ⟨u, hu, hbad⟩)

def bestMove (g : Arena State) (rank : State → Nat)
    (descending : ∀ s t, t ∈ g.moves s → rank t < rank s) (s : State) : Option State :=
  let value := rankEval g rank descending
  match g.terminal s with
  | some _ => none
  | none =>
    match value s with
    | .win => (g.moves s).find? (fun t => decide (value t = .loss))
    | .draw => (g.moves s).find? (fun t => decide (value t = .draw))
    | .loss => (g.moves s).head?

def Value.other : Value → Value
  | .win => .loss
  | .loss => .win
  | .draw => .draw

private theorem findHit {l : List State} {test : State → Bool}
    (w : ∃ s, s ∈ l ∧ test s = true) :
    ∃ t, l.find? test = some t ∧ t ∈ l ∧ test t = true := by
  cases hf : l.find? test with
  | none =>
      obtain ⟨s, hm, hp⟩ := w
      exact False.elim ((List.find?_eq_none.mp hf s hm) hp)
  | some t => exact ⟨t, rfl, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

/-- At any nonterminal node the evaluator returns a legal move achieving
its advertised result relative to the original player. -/
theorem bestMove_correct (g : Arena State) (rank : State → Nat)
    (descending : ∀ s t, t ∈ g.moves s → rank t < rank s) (s : State)
    (hnt : g.terminal s = none) :
    ∃ t, bestMove g rank descending s = some t ∧ t ∈ g.moves s ∧
      rankEval g rank descending t = (rankEval g rank descending s).other := by
  have hv := rankEval_valid g rank descending
  cases hs : rankEval g rank descending s with
  | win =>
    obtain ⟨t, hm, ht, _⟩ := hv.win s hnt hs
    obtain ⟨u, hu, hum, hut⟩ := findHit
      (l := g.moves s) (test := fun a => decide (rankEval g rank descending a = .loss))
      ⟨t, hm, decide_eq_true ht⟩
    exact ⟨u, by simpa [bestMove, hnt, hs] using hu, hum, of_decide_eq_true hut⟩
  | draw =>
    obtain ⟨t, hm, ht⟩ := (hv.draw s hnt hs).1
    obtain ⟨u, hu, hum, hut⟩ := findHit
      (l := g.moves s) (test := fun a => decide (rankEval g rank descending a = .draw))
      ⟨t, hm, decide_eq_true ht⟩
    exact ⟨u, by simpa [bestMove, hnt, hs] using hu, hum, of_decide_eq_true hut⟩
  | loss =>
    obtain ⟨t, hm⟩ := g.nonempty s hnt
    cases hls : g.moves s with
    | nil => simp [hls] at hm
    | cons u us =>
      have hum : u ∈ g.moves s := by simp [hls]
      exact ⟨u, by simp [bestMove, hnt, hs, hls], by simp,
        (hv.loss s hnt hs u hum).1⟩

end ClassicGames.Retrograde

#print axioms ClassicGames.Retrograde.rankEval_valid

#print axioms ClassicGames.Retrograde.bestMove_correct
