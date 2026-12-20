import DoubleSix.Full
import DoubleSix.Approx

/-! Executable finite-depth evaluator. The state subtype contains the
invariant proof but the proof is erased at execution. -/
namespace DoubleSix.Executable
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Bear (rolls)

structure Rewards (C : Type) where
  canOffer : Bool → C → Bool
  accepted : Bool → C → C
  pass : Bool → C → ℚ
  win : Bool → C → Side → ℚ

variable {C : Type} (rewards : Rewards C)

noncomputable def terms : Terms C where
  canOffer := rewards.canOffer
  accepted := rewards.accepted
  pass t c := rewards.pass t c
  win t c l := rewards.win t c l

abbrev Vector (C : Type) := State C → ℚ
noncomputable def embed (u : Vector C) : State C → ℝ := fun s => (u s : ℝ)

instance (b : Board) : Decidable (finished b) := by unfold finished active; infer_instance

def after (u : Vector C) (s : State C) (c : C) {r : Roll} (m : Plays s r) : ℚ :=
  if h : finished m.val.2.swap then rewards.win s.2.1 c m.val.2.2
  else
    let v := turn_valid s.1.property.1 m.property
    let a := turn_unlocked m.property s.1.property.2.1
    u (⟨m.val.2.swap,valid_swap v,a,h⟩,!s.2.1,c)

theorem after_correct (u : Vector C) (s : State C) (c : C) (r : Roll) (m : Plays s r) :
    (after rewards u s c m : ℝ) =
      pay _ (embed u) (next (terms rewards) s c r m) := by
  by_cases h : finished m.val.2.swap <;>
    simp [after,next,h,pay,embed,terms]

def prefer (t : Bool) (x y : ℚ) : Bool := if t then decide (x ≤ y) else decide (y ≤ x)

def best {X : Type} (t : Bool) (f : X → ℚ) (x : X) : List X → X
| [] => x
| y::ys =>
  let b := best t f x ys
  if prefer t (f y) (f b) then y else b

theorem best_correct {X Y : Type} (t : Bool) (f : X → ℚ) (g : Y → ℝ) (p : X → Y)
    (hf : ∀ x, (f x : ℝ) = g (p x)) (x : X) (l : List X) :
    (f (best t f x l) : ℝ) = fold g (tree t (p x) (l.map p)) := by
  induction l with
  | nil => exact hf x
  | cons y ys ih =>
    cases t <;> simp only [List.map_cons,tree,Bool.false_eq_true,if_true,if_false,fold,
      best,prefer,decide_eq_true_eq,← ih,← hf]
    · split
      · exact (max_eq_left (by exact_mod_cast (by assumption : f (best false f x ys) ≤ f y))).symm
      · exact (max_eq_right (by exact_mod_cast (le_of_not_ge (by assumption) :
            f y ≤ f (best false f x ys)))).symm
    · split
      · exact (min_eq_left (by exact_mod_cast (by assumption : f y ≤ f (best true f x ys)))).symm
      · exact (min_eq_right (by exact_mod_cast (le_of_not_ge (by assumption) :
            f (best true f x ys) ≤ f y))).symm

def checker (u : Vector C) (s : State C) (c : C) (r : Roll) : Plays s r :=
  best s.2.1 (after rewards u s c) (base s r) (moves s.1.val r.1 r.2).attach

theorem checker_correct (u : Vector C) (s : State C) (c : C) (r : Roll) :
    (after rewards u s c (checker rewards u s c r) : ℝ) =
    fold (pay _ (embed u)) (choices (terms rewards) s c r) :=
  best_correct s.2.1 (after rewards u s c) (pay _ (embed u)) (next (terms rewards) s c r)
    (after_correct rewards u s c r) (base s r) _

def roll (u : Vector C) (s : State C) (c : C) : ℚ :=
  (rolls.map fun r => after rewards u s c (checker rewards u s c r)).sum / 36

theorem sum_rat (l : List Roll) (f : Roll → ℚ) (g : Roll → ℝ)
    (h : ∀ r, (f r : ℝ) = g r) : ((l.map f).sum : ℝ) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons r l ih => simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih,h]

theorem roll_correct (u : Vector C) (s : State C) (c : C) :
    (roll rewards u s c : ℝ) =
      post _ (embed u) (Sum.inr (choices (terms rewards) s c)) := by
  unfold roll post
  simp only [Rat.cast_div,Rat.cast_ofNat,Sum.elim_inr]
  rw [sum_rat _ _ _ (checker_correct rewards u s c)]

def step (u : Vector C) (s : State C) : ℚ :=
  let t := s.2.1
  let c := s.2.2
  let a := roll rewards u s c
  if rewards.canOffer t c then
    let b := rewards.pass t c
    let d := roll rewards u s (rewards.accepted t c)
    if t then min a (max b d) else max a (min b d)
  else a

theorem exact_step (u : Vector C) :
    embed (step rewards u) = T _ (game (terms rewards)) (embed u) := by
  funext s
  change (step rewards u s : ℝ) = _
  simp only [step,T,game]
  change _ = fold _ (if rewards.canOffer s.2.1 s.2.2 then _ else _)
  by_cases h : rewards.canOffer s.2.1 s.2.2 = true
  · simp only [h, if_true]
    cases e : s.2.1 <;> simp [fold,roll_correct] <;> rfl
  · simp only [h,if_false,fold]; exact roll_correct _ _ _ _

def evaluate (n : ℕ) (start : ℚ) : Vector C := (step rewards)^[n] (fun _ => start)

theorem exact_iterate (n : ℕ) (start : ℚ) :
    embed (evaluate rewards n start) =
    (T _ (game (terms rewards)))^[n] (fun _ => (start : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold evaluate at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',exact_step,ih]

#print axioms exact_iterate
end DoubleSix.Executable
