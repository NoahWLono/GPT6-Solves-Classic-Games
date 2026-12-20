import DoubleSix.Rational

/-!
Reprice the terminal rewards of a single frozen pair of policies.
This is a positive rational linear functional on the exit labels,
even when the policies were chosen using nonrational utilities.
-/
namespace DoubleSix.Frozen
open DoubleSix.Arena DoubleSix.Rules DoubleSix.Rational
open DoubleSix.Bear (rolls mass)

variable {S : Type} {G : Layout S}

structure Path (G : Layout S) where
  turn : ∀ s, Resolved G s
  start : Roll → ℝ ⊕ S

variable (m : Path G)

def replace (f : ℝ → ℝ) {s : S} {r : Roll} (a : Leaf G s r) : Leaf G s r where
  play := a.play
  legal := a.legal
  target := a.target.map f id
  follows := by
    intro t e
    apply a.follows
    cases h : a.target <;> simp [h] at e ⊢
    exact e

def game (f : ℝ → ℝ) : Game G := fun s => Choice.leaf <|
  (m.turn s).elim (fun z => Sum.inl (f z))
    (fun u => .inr fun r => .leaf (replace f (u r)))

noncomputable def avg (l : List Roll) (f : Roll → ℝ) :=
  (l.map f).sum / (l.length:ℝ)

noncomputable def action (f : ℝ → ℝ) (u : S → ℝ) {s : S} (a : Resolved G s) :=
  a.elim f (fun k => avg rolls fun r => (k r).target.elim f u)

theorem apply_game (f : ℝ → ℝ) (u : S → ℝ) (s : S) :
    T G (game m f) u s = action f u (m.turn s) := by
  unfold T game action
  cases m.turn s with
  | inl => rfl
  | inr a =>
    have e (r : Roll) : pay G u (replace f (a r)) = (a r).target.elim f u := by
      simp only [pay,replace]
      cases (a r).target <;> rfl
    simp only [fold,post,Sum.elim_inr,e,avg,mass.1]
    norm_num

variable [Fintype S]
noncomputable def run (f : ℝ → ℝ) := value G (game m f)
noncomputable def readout (f : ℝ → ℝ) := avg Cube.opening fun r =>
  (m.start r).elim f (run m f)

theorem fixed (f : ℝ → ℝ) (s : S) :
    action f (run m f) (m.turn s) = run m f s := by
  rw [← apply_game,run,equation]

theorem unique_run (f : ℝ → ℝ) (v : S → ℝ)
    (h : ∀ s, action f v (m.turn s) = v s) : run m f = v := by
  apply (unique G (game m f)).unique (equation _ _)
  funext s
  rw [apply_game,h]

theorem avg_linear (l : List Roll) {a b : ℝ} (f g h : Roll → ℝ)
    (e : ∀ r, h r = a*f r + b*g r) : avg l h = a * avg l f + b * avg l g := by
  have s : (l.map h).sum = a * (l.map f).sum + b * (l.map g).sum := by
    induction l with
    | nil => simp
    | cons r t ih => simp only [List.map_cons,List.sum_cons,ih,e]; ring
  unfold avg
  rw [s]
  ring

theorem linear (a b : ℝ) (f g : ℝ → ℝ) :
    readout m (fun z => a*f z + b*g z) = a * readout m f + b * readout m g := by
  let h := fun z => a*f z + b*g z
  let v := fun s => a * run m f s + b * run m g s
  have lift (t : ℝ ⊕ S) :
      t.elim h v = a * t.elim f (run m f) + b * t.elim g (run m g) := by
    cases t <;> rfl
  have e : run m h = v := by
    apply unique_run
    intro s
    unfold v
    conv => rhs; rw [← fixed m f s,← fixed m g s]
    cases m.turn s with
    | inl => rfl
    | inr k => exact avg_linear _ _ _ _ (fun r => lift (k r).target)
  unfold readout
  change avg _ (fun r => (m.start r).elim h (run m h)) = _
  rw [e]
  exact avg_linear _ _ _ _ (fun r => lift (m.start r))

theorem avg_bounds (l : List Roll) (len : 0 < l.length) {f : Roll → ℝ}
    (h : ∀ r, 0 ≤ f r ∧ f r ≤ 1) : 0 ≤ avg l f ∧ avg l f ≤ 1 := by
  have p : 0 < (l.length:ℝ) := by exact_mod_cast len
  have bound : 0 ≤ (l.map f).sum ∧ (l.map f).sum ≤ (l.length:ℝ) := by
    clear len p
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor
      · exact add_nonneg (h r).1 ih.1
      · rw [add_comm]; exact add_le_add ih.2 (h r).2
  exact ⟨div_nonneg bound.1 p.le,(div_le_one p).mpr bound.2⟩

theorem bounds {f : ℝ → ℝ} (ok : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    0 ≤ readout m f ∧ readout m f ≤ 1 := by
  have leaf {u : S → ℝ} (hu : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (t : ℝ ⊕ S) :
      0 ≤ t.elim f u ∧ t.elim f u ≤ 1 := by
    cases t with
    | inl z => exact ok z
    | inr s => exact hu s
  have step {u : S → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1) (s : S) :
      0 ≤ T G (game m f) u s ∧ T G (game m f) u s ≤ 1 := by
    rw [apply_game]
    cases m.turn s with
    | inl z => exact ok z
    | inr a => exact avg_bounds rolls (by rw [mass.1]; decide) (fun r => leaf hu (a r).target)
  obtain ⟨lo,hi⟩ := enclose G (game m f) (fun _ => 0) (fun _ => 1)
    (fun s => (step (u:=fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) s).1)
    (fun s => (step (u:=fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) s).2)
  exact avg_bounds Cube.opening (by rw [Cube.opening_mass.2.1]; decide)
    (fun r => leaf (u:=run m f) (fun s => ⟨lo s,hi s⟩) (m.start r))

theorem rational {f : ℝ → ℝ} (h : ∀ z, RatValue (f z)) :
    RatValue (readout m f) := by
  have valid : validGame _ (game m f) := by
    intro s
    unfold game
    cases m.turn s with
    | inl z => exact h z
    | inr a =>
      intro r z
      simp only [replace]
      cases (a r).target with
      | inr t => simp
      | inl x => simp only [Sum.map_inl,Sum.inl.injEq]; rintro rfl; exact h x
  let g := fun r => (m.start r).elim f (run m f)
  have hg (r) : RatValue (g r) := by
    unfold g
    cases m.start r with
    | inl z => exact h z
    | inr s => exact rational_value _ _ valid s
  choose q eq using hg
  exact ⟨(Cube.opening.map q).sum / (Cube.opening.length:ℚ), by
    simp [readout,avg, List.map_map,Function.comp_def,eq,g]⟩
end DoubleSix.Frozen
