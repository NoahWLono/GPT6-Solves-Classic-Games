import DoubleSix.Piecewise

/-! Compiling one normalized money turn to a rational expression with
one variable per pre-roll state. No fixed point is presumed unique. -/
namespace DoubleSix.Circuit
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Piecewise
open DoubleSix.Executable (terms)
open DoubleSix.Bear (rolls)

variable {X Y S : Type}

def select (low : Bool) (base : Expr S) : List (Expr S) → Expr S
  | [] => base
  | h::t => .pick low h (select low base t)

theorem select_eq (low : Bool) (x : S → ℝ) (f : X → Expr S)
    (g : X → Y) (p : Y → ℝ) (link : ∀ i, Piecewise.value x (f i) = p (g i))
    (b : X) (l : List X) :
    Piecewise.value x (select low (f b) (l.map f)) = fold p (tree low (g b) (l.map g)) := by
  induction l with
  | nil => exact link b
  | cons _ _ ih => cases low <;> simp [select,Piecewise.value,tree,fold,link,ih]

def total : List (Expr S) → Expr S
  | [] => .number 0
  | h::t => .add h (total t)

theorem total_eq (x : S → ℝ) (f : X → Expr S) (g : X → ℝ)
    (link : ∀ i, Piecewise.value x (f i) = g i) (l : List X) :
    Piecewise.value x (total (l.map f)) = (l.map g).sum := by
  induction l with
  | nil => simp [total,Piecewise.value]
  | cons _ _ ih => simp [total,Piecewise.value,ih,link]

variable (j : Bool) (s : Node)

def after (r : Roll) (m : Plays s r) : Expr Node :=
  if h : finished m.val.2.swap then .number ((unitRoll j).win s.2.1 s.2.2 m.val.2.2)
  else
    let v := turn_valid s.1.property.1 m.property
    let u := turn_unlocked m.property s.1.property.2.1
    .state (⟨m.val.2.swap,valid_swap v,u,h⟩,!s.2.1,s.2.2)

theorem after_eq (x : Node → ℝ) (r : Roll) (m : Plays s r) :
    Piecewise.value x (after j s r m) =
      pay _ x (next (terms (unitRoll j)) s s.2.2 r m) := by
  by_cases h : finished m.val.2.swap <;>
    simp [after,next,h,pay,Piecewise.value,terms]

def rolled (r : Roll) : Expr Node :=
  select s.2.1 (after j s r (base s r))
    ((moves s.1.val r.1 r.2).attach.map (after j s r))

theorem rolled_eq (x : Node → ℝ) (r : Roll) :
    Piecewise.value x (rolled j s r) =
      fold (pay _ x) (choices (terms (unitRoll j)) s s.2.2 r) :=
  select_eq s.2.1 x (after j s r) (next (terms (unitRoll j)) s s.2.2 r)
    (pay _ x) (after_eq j s x r) (base s r) _

def average : Expr Node := .scale (1/36) (total (rolls.map (rolled j s)))

theorem average_eq (x : Node → ℝ) : Piecewise.value x (average j s) = R j x s := by
  rw [average,Piecewise.value,total_eq x (rolled j s) _ (rolled_eq j s x)]
  change _ = (rolls.map fun r =>
    fold (pay _ x) (choices (terms (unitRoll j)) s s.2.2 r)).sum / 36
  push_cast
  ring

def program : Expr Node :=
  if mayOffer s then
    if s.2.1 then .pick true (average j s)
      (.pick false (.number (-1)) (.scale 2 (average j (afterTake s))))
    else .pick false (average j s)
      (.pick true (.number 1) (.scale 2 (average j (afterTake s))))
  else average j s

theorem program_eq (x : Node → ℝ) : Piecewise.value x (program j s) = F j x s := by
  unfold program F
  split
  · split <;> simp [Piecewise.value,average_eq]
  · exact average_eq _ _ _

#print axioms program_eq
end DoubleSix.Circuit

namespace DoubleSix.Circuit
open DoubleSix.Piecewise DoubleSix.Unlimited DoubleSix.Rules
variable {S : Type}

theorem select_positive (k : Bool) (b : Expr S) (hb : Positive b)
    (l : List (Expr S)) (h : ∀ i ∈ l, Positive i) : Positive (select k b l) := by
  induction l with
  | nil => exact hb
  | cons i l ih =>
    exact ⟨h i List.mem_cons_self,ih fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem total_positive (l : List (Expr S)) (h : ∀ i ∈ l, Positive i) :
    Positive (total l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact ⟨h i List.mem_cons_self,ih fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem avg_positive (j : Bool) (s : Node) : Positive (average j s) := by
  have ok (r : Roll) (m : Full.Plays s r) : Positive (after j s r m) := by
    unfold after
    split <;> trivial
  apply And.intro (by norm_num : (0:ℚ) ≤ 1/36)
  apply total_positive
  intro a ha
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
  unfold rolled
  apply select_positive _ _ (ok _ _)
  intro t ht
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ht
  exact ok _ _

theorem positive (j : Bool) (s : Node) : Positive (program j s) := by
  unfold program
  split
  · split <;> exact ⟨avg_positive j s,trivial,by norm_num,avg_positive j (afterTake s)⟩
  · exact avg_positive j s

#print axioms positive
end DoubleSix.Circuit
