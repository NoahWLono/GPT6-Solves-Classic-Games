import Retrograde

namespace ClassicGames.Retrograde

variable {State : Type}

def checkAt (g : Arena State) (c : Table State) (s : State) : Bool :=
  match g.terminal s with
  | some v => decide (c.label s = v)
  | none =>
    match c.label s with
    | .win => (g.moves s).any (fun t =>
        decide (c.label t = .loss ∧ c.rank t < c.rank s))
    | .loss => (g.moves s).all (fun t =>
        decide (c.label t = .win ∧ c.rank t < c.rank s))
    | .draw => ((g.moves s).any (fun t => decide (c.label t = .draw))) &&
        ((g.moves s).all (fun t => decide (c.label t ≠ .loss)))

def check (g : Arena State) (c : Table State) (states : List State) : Bool :=
  states.all (checkAt g c)

theorem valid_of_check {g : Arena State} {c : Table State}
    {states : List State} (covered : ∀ s, s ∈ states)
    (pass : check g c states = true) : Valid g c := by
  have ok (s : State) : checkAt g c s = true := List.all_eq_true.mp pass s (covered s)
  constructor
  · intro s v ht
    simpa [checkAt, ht] using ok s
  · intro s ht hl
    simpa [checkAt, ht, hl, List.any_eq_true, and_assoc] using ok s
  · intro s ht hl
    simpa [checkAt, ht, hl, List.all_eq_true] using ok s
  · intro s ht hl
    simpa [checkAt, ht, hl, List.any_eq_true, List.all_eq_true] using ok s

end ClassicGames.Retrograde

