import FullExact

namespace ClassicGames.History
open Retrograde

variable {P : Type} [DecidableEq P]

def visits (s : State P) (p : P) : Nat :=
  ((s.current :: s.prior).filter (· = p)).length

/-- Preserve literal third-occurrence opportunities under all future increments.
Any lower-clock count already at three imposes no constraint on the
higher-clock count: that lower history cannot claim a third visit to that key
before reset. -/
def Safer (low high : State P) : Prop :=
  low.current = high.current ∧ low.quiet ≤ high.quiet ∧
    ∀ p, 3 ≤ visits low p ∨ visits low p = visits high p

theorem safer_refl (s : State P) : Safer s s :=
  ⟨rfl, Nat.le_refl _, fun _ => Or.inr rfl⟩

theorem safer_trans {low mid high : State P} (a : Safer low mid) (b : Safer mid high) :
    Safer low high := by
  refine ⟨a.1.trans b.1, Nat.le_trans a.2.1 b.2.1, ?_⟩
  intro p
  rcases a.2.2 p with hl | e
  · exact Or.inl hl
  · rcases b.2.2 p with hm | e'
    · exact Or.inl (e.symm ▸ hm)
    · exact Or.inr (e.trans e')

/-- The exact condition for safe claim transfer under every possible
number of future visits to one key. A larger count is not itself safer. -/
theorem future_third_implication (low high : Nat) :
    (∀ k, low + k = 2 → high + k = 2) ↔ (3 ≤ low ∨ low = high) := by
  constructor
  · intro h
    by_cases hl : 3 ≤ low
    · exact Or.inl hl
    · have hh := h (2 - low) (by omega)
      exact Or.inr (by omega)
  · rintro (hl | he) k hk <;> omega

/-- Only keys present in at least one history can have unequal counts. -/
def saferCheck (low high : State P) : Bool :=
  decide (low.current = high.current ∧ low.quiet ≤ high.quiet) &&
    ((low.current :: low.prior) ++ (high.current :: high.prior)).all fun p =>
      decide (3 ≤ visits low p ∨ visits low p = visits high p)

theorem saferCheck_correct (low high : State P) :
    saferCheck low high = true ↔ Safer low high := by
  simp only [saferCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨h.1, h.2, ?_⟩
    intro p
    by_cases hm : p ∈ (low.current :: low.prior) ++ (high.current :: high.prior)
    · exact ha p hm
    · have hzero (xs : List P) (hn : p ∉ xs) : (xs.filter (· = p)).length = 0 := by
        have he : xs.filter (· = p) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro t ht
          have ht' : t ≠ p := fun e => hn (e ▸ ht)
          simp [ht']
        simp [he]
      unfold visits
      rw [hzero _ (fun h => hm (List.mem_append_left _ h)),
        hzero _ (fun h => hm (List.mem_append_right _ h))]
      exact Or.inr rfl
  · intro h
    exact ⟨⟨h.1,h.2.1⟩, fun p _ => h.2.2 p⟩

theorem safer_next {low high : State P} (h : Safer low high) (p : P) (b : Bool) :
    Safer (next low p b) (next high p b) := by
  cases b with
  | true => simp [Safer, next]
  | false =>
    refine ⟨rfl, ?_, ?_⟩
    · change min quietLimit (low.quiet + 1) ≤ min quietLimit (high.quiet + 1)
      have := h.2.1
      omega
    · intro q
      have he := h.2.2 q
      change 3 ≤ ((p :: low.current :: low.prior).filter (· = q)).length ∨
        ((p :: low.current :: low.prior).filter (· = q)).length =
        ((p :: high.current :: high.prior).filter (· = q)).length
      have addCount (xs : List P) :
          ((p :: xs).filter (· = q)).length =
          (xs.filter (· = q)).length + if p = q then 1 else 0 := by
        by_cases hp : p = q <;> simp [List.filter_cons, hp]
      rw [addCount, addCount]
      change 3 ≤ visits low q + (if p = q then 1 else 0) ∨
        visits low q + (if p = q then 1 else 0) =
          visits high q + (if p = q then 1 else 0)
      rcases he with hl | he
      · exact Or.inl (by omega)
      · exact Or.inr (congrArg (· + (if p = q then 1 else 0)) he)

theorem safer_available (m : BoardMoves P) {low high : State P}
    (h : Safer low high) (a : available m low) : available m high := by
  rcases a with hc | ⟨p, hm, hr⟩
  · exact Or.inl (Nat.le_trans hc h.2.1)
  · apply Or.inr
    refine ⟨p, by rwa [← h.1], ?_⟩
    have he := h.2.2 p
    change visits low p = 2 at hr
    change visits high p = 2
    rcases he with hl | he <;> omega

theorem ordinary_edge (m : BoardMoves P) (s : State P) (pb : P × Bool)
    (hm : pb ∈ m s.current) : some (next s pb.1 pb.2) ∈ fullMoves m (some s) := by
  have he : (m s.current).isEmpty = false := by
    cases hx : m s.current <;> simp_all
  have hd : some (next s pb.1 pb.2) ∈
      (m s.current).map (fun x => some (next s x.1 x.2)) :=
    List.mem_map.mpr ⟨pb, hm, rfl⟩
  by_cases hc : available m s <;> simp [fullMoves, he, hc, hd]

theorem draw_edge_iff (m : BoardMoves P) (s : State P) :
    none ∈ fullMoves m (some s) ↔ (m s.current).isEmpty = false ∧ available m s := by
  by_cases hc : available m s <;> cases he : (m s.current).isEmpty <;>
    simp [fullMoves, he, hc, List.mem_map]

/-- Optional draw claims are simulated only from the lower-clock history
to the higher-clock history. Ordinary moves match both ways. -/
def Matched : Node P → Node P → Prop
  | none, none => True
  | some low, some high => Safer low high
  | _, _ => False

theorem matched_terminal (m : BoardMoves P) {low high : Node P} (h : Matched low high) :
    (fullArena m).terminal low = (fullArena m).terminal high := by
  cases low <;> cases high <;> try contradiction
  · rfl
  · exact congrArg (fun p => if (m p).isEmpty then some Value.loss else none) h.1

theorem match_low_edge (m : BoardMoves P) {low high child : Node P}
    (h : Matched low high) (hm : child ∈ (fullArena m).moves low) :
    ∃ target, target ∈ (fullArena m).moves high ∧ Matched child target := by
  cases low with
  | none => change child ∈ ([] : List (Node P)) at hm; simp at hm
  | some low =>
    cases high with
    | none => contradiction
    | some high =>
      cases child with
      | none =>
        obtain ⟨he, hc⟩ := (draw_edge_iff m low).mp hm
        exact ⟨none, (draw_edge_iff m high).mpr ⟨by rwa [← h.1], safer_available m h hc⟩, trivial⟩
      | some child =>
        obtain ⟨pb, hp, rfl⟩ := full_some_edge m hm
        exact ⟨some (next high pb.1 pb.2), ordinary_edge m high pb (by rwa [← h.1]),
          safer_next h pb.1 pb.2⟩

theorem match_high_ordinary (m : BoardMoves P) {low high : Node P} {child : State P}
    (h : Matched low high) (hm : some child ∈ (fullArena m).moves high) :
    ∃ target, target ∈ (fullArena m).moves low ∧ Matched target (some child) := by
  cases high with
  | none => change some child ∈ ([] : List (Node P)) at hm; simp at hm
  | some high =>
    cases low with
    | none => contradiction
    | some low =>
      obtain ⟨pb, hp, rfl⟩ := full_some_edge m hm
      exact ⟨some (next low pb.1 pb.2), ordinary_edge m low pb (by rwa [h.1]),
        safer_next h pb.1 pb.2⟩

theorem matched_forces (m : BoardMoves P) {low high : Node P} {g : Goal}
    (f : Forces (fullArena m) g high) : Matched low high → Forces (fullArena m) g low := by
  induction f generalizing low with
  | terminal ht =>
    intro h
    exact .terminal ((matched_terminal m h).trans ht)
  | @winStep s t ht hm hf ih =>
    intro h
    cases t with
    | none => cases hf with
      | terminal ht' => simp [fullArena, boardTerminal, Goal.value] at ht'
      | lossStep ht' _ => simp [fullArena, boardTerminal] at ht'
    | some t =>
      obtain ⟨u, hu, he⟩ := match_high_ordinary m h hm
      exact .winStep ((matched_terminal m h).trans ht) hu (ih he)
  | @lossStep s ht _ ih =>
    intro h
    apply Forces.lossStep ((matched_terminal m h).trans ht)
    intro u hu
    obtain ⟨t, hm, he⟩ := match_low_edge m h hu
    exact ih t hm he

end ClassicGames.History

namespace ClassicGames.Checkers
open History Retrograde

/-- Verified decisive value reuse; no implication about distance to win. -/
theorem full_value_decisive_reuse {low high : FullNode} (g : Goal)
    (h : Matched (Trace.project historyMoves low) (Trace.project historyMoves high))
    (v : fullValue high = g.value) : fullValue low = g.value := by
  have lift (g : Goal) (f : Forces (Trace.traceArena historyMoves) g high) :
      Forces (Trace.traceArena historyMoves) g low := by
    have ff := (Trace.trace_forces_iff historyMoves measure measure_link g high).mp f
    exact (Trace.trace_forces_iff historyMoves measure measure_link g low).mpr
      (matched_forces historyMoves ff h)
  cases g with
  | win => exact (full_value_correct low).1.mpr (lift .win ((full_value_correct high).1.mp v))
  | loss => exact (full_value_correct low).2.1.mpr (lift .loss ((full_value_correct high).2.1.mp v))

/-- Verified draw-label reuse in the opposite direction. A best move still
requires a newly checked witness. -/
theorem full_value_draw_reuse {low high : FullNode}
    (h : Matched (Trace.project historyMoves low) (Trace.project historyMoves high))
    (v : fullValue low = .draw) : fullValue high = .draw := by
  cases hv : fullValue high with
  | draw => rfl
  | win => have he := full_value_decisive_reuse .win h hv; rw [v] at he; contradiction
  | loss => have he := full_value_decisive_reuse .loss h hv; rw [v] at he; contradiction

/-- A miss remains distinct from a drawing result. The cache supplies a
value only; callers needing a move must obtain and check a witness. -/
def reuseLabel (saved query : State Position) (value : Value) : Option Value :=
  let accepts := match value with
    | .draw => saferCheck saved query
    | _ => saferCheck query saved
  if accepts then some value else none

theorem reuseLabel_sound {saved query : {h : Trace Position // Trace.Legal historyMoves h}}
    {v : Value} (hv : fullValue (some saved) = v)
    (hh : reuseLabel saved.val.compress query.val.compress v = some v) :
    fullValue (some query) = v := by
  cases v with
  | win =>
    apply full_value_decisive_reuse .win (high := some saved) _ hv
    apply (saferCheck_correct _ _).mp
    simpa [reuseLabel] using hh
  | loss =>
    apply full_value_decisive_reuse .loss (high := some saved) _ hv
    apply (saferCheck_correct _ _).mp
    simpa [reuseLabel] using hh
  | draw =>
    apply full_value_draw_reuse (low := some saved) _ hv
    apply (saferCheck_correct _ _).mp
    simpa [reuseLabel] using hh

#print axioms History.future_third_implication
#print axioms full_value_decisive_reuse
#print axioms full_value_draw_reuse
#print axioms reuseLabel_sound

end ClassicGames.Checkers
