import Std

namespace ClassicGames
namespace Retrograde

/-- Labels are relative to the side to move. A decisive edge changes perspective. -/
inductive Value where
  | win | loss | draw
  deriving DecidableEq, Repr

inductive Goal where
  | win | loss
  deriving DecidableEq, Repr

def Goal.value : Goal → Value
  | .win => .win
  | .loss => .loss

structure Arena (State : Type) where
  moves : State → List State
  terminal : State → Option Value
  /-- A player cannot choose a nonexistent edge in a nonterminal position. -/
  nonempty : ∀ s, terminal s = none → ∃ t, t ∈ moves s

variable {State : Type}

/-- A proof of a forced decisive outcome, not just a fixed-point equation.
The player claiming the win picks a move on their turn; on the other
player's turn the proof covers every legal response. The judgment is
inductive: looping forever does not witness a win. -/
inductive Forces (g : Arena State) : Goal → State → Prop where
  | terminal {goal s} : g.terminal s = some goal.value → Forces g goal s
  | winStep {s t} : g.terminal s = none → t ∈ g.moves s →
      Forces g .loss t → Forces g .win s
  | lossStep {s} : g.terminal s = none →
      (∀ t, t ∈ g.moves s → Forces g .win t) → Forces g .loss s

structure Table (State : Type) where
  label : State → Value
  rank : State → Nat

/-- Local conditions checked by a tablebase verifier. Strict ranks rule out
a cycle of allegedly decisive positions with no path to a decisive terminal. -/
structure Valid (g : Arena State) (c : Table State) : Prop where
  terminal : ∀ s v, g.terminal s = some v → c.label s = v
  win : ∀ s, g.terminal s = none → c.label s = .win →
    ∃ t, t ∈ g.moves s ∧ c.label t = .loss ∧ c.rank t < c.rank s
  loss : ∀ s, g.terminal s = none → c.label s = .loss →
    ∀ t, t ∈ g.moves s → c.label t = .win ∧ c.rank t < c.rank s
  draw : ∀ s, g.terminal s = none → c.label s = .draw →
    (∃ t, t ∈ g.moves s ∧ c.label t = .draw) ∧
    (∀ t, t ∈ g.moves s → c.label t ≠ .loss)

theorem forces_agree {g : Arena State} {c : Table State}
    (h : Valid g c) {goal : Goal} {s : State} (hf : Forces g goal s) :
    c.label s = goal.value := by
  induction hf with
  | terminal ht => exact h.terminal _ _ ht
  | @winStep s t hnt hm _ ih =>
      cases hs : c.label s with
      | win => rfl
      | loss =>
          have hx := (h.loss s hnt hs t hm).1
          simp [Goal.value, hx] at ih
      | draw => exact False.elim ((h.draw s hnt hs).2 t hm ih)
  | @lossStep s hnt _ ih =>
      cases hs : c.label s with
      | win =>
          obtain ⟨t, hm, ht, _⟩ := h.win s hnt hs
          have hx := ih t hm
          simp [Goal.value, ht] at hx
      | loss => rfl
      | draw =>
          obtain ⟨t, hm, ht⟩ := (h.draw s hnt hs).1
          have hx := ih t hm
          simp [Goal.value, ht] at hx

theorem labels_force {g : Arena State} {c : Table State}
    (h : Valid g c) (s : State) (goal : Goal)
    (hs : c.label s = goal.value) : Forces g goal s := by
  cases ht : g.terminal s with
  | some v =>
      have hlabel := h.terminal s v ht
      apply Forces.terminal
      exact ht.trans (congrArg some (hlabel.symm.trans hs))
  | none =>
      cases goal with
      | win =>
          obtain ⟨t, hm, hl, hr⟩ := h.win s ht hs
          exact Forces.winStep ht hm (labels_force h t .loss hl)
      | loss =>
          apply Forces.lossStep ht
          intro t hm
          obtain ⟨hl, hr⟩ := h.loss s ht hs t hm
          exact labels_force h t .win hl
termination_by c.rank s

/-- Every queried position receives its game-theoretic label. -/
theorem classification {g : Arena State} {c : Table State}
    (h : Valid g c) (s : State) :
    (c.label s = .win ↔ Forces g .win s) ∧
    (c.label s = .loss ↔ Forces g .loss s) ∧
    (c.label s = .draw ↔ ¬ Forces g .win s ∧ ¬ Forces g .loss s) := by
  refine ⟨⟨labels_force h s .win, forces_agree h⟩,
    ⟨labels_force h s .loss, forces_agree h⟩, ?_⟩
  constructor
  · intro hd
    constructor
    · intro hf
      have he := forces_agree h hf
      simp [hd, Goal.value] at he
    · intro hf
      have he := forces_agree h hf
      simp [hd, Goal.value] at he
  · rintro ⟨hw, hl⟩
    cases hs : c.label s with
    | win => exact False.elim (hw (labels_force h s .win hs))
    | loss => exact False.elim (hl (labels_force h s .loss hs))
    | draw => rfl

end Retrograde
end ClassicGames

#print axioms ClassicGames.Retrograde.classification

