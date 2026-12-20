import DoubleSix.Arena
import DoubleSix.Cube

/-! Build an actual operator using every legal trace on every valid live
unlocked 15-checker board. Agreements on lower-score awards are parameters.
In player-zero coordinates false maximizes, true minimizes. -/
namespace DoubleSix.Full
open Rules Arena

abbrev Position := {b : Board // Valid 15 b ∧ unlocked b ∧ ¬finished b}
abbrev Code := Fin 15 → Fin 26

def encode (l : Side) (hl : l.length=15) (h : ∀ x ∈ l, x ≤ 25) : Code :=
  fun i => let j : Fin l.length := ⟨i.val,by rw [hl]; exact i.isLt⟩
           ⟨l.get j, Nat.lt_succ_of_le (h _ (l.get_mem j))⟩

theorem inj {l r hl hr h g} (eq : encode l hl h = encode r hr g) : l=r := by
  apply List.ext_get (hl.trans hr.symm)
  intro n ln rn
  exact congrArg Fin.val (congrFun eq ⟨n,by omega⟩)

def pack (p : Position) : Code × Code :=
  let v := p.property.1
  (encode p.val.1 v.1 v.2.2.1,encode p.val.2 v.2.1 v.2.2.2.1)

theorem injective : Function.Injective pack := by
  intro x y h
  simp only [pack, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (inj h.1) (inj h.2))

noncomputable instance : Fintype Position :=
  letI := Finite.of_injective pack injective
  Fintype.ofFinite _

structure Terms (C : Type) where
  canOffer : Bool → C → Bool
  accepted : Bool → C → C
  pass : Bool → C → ℝ
  win : Bool → C → Side → ℝ

abbrev State (C : Type) := Position × Bool × C
variable {C : Type}

def layout (C : Type) : Layout (State C) where
  board s := s.1.val
  valid s := s.1.property.1
  unlocked s := s.1.property.2.1
  live s := s.1.property.2.2

theorem opponent_still {b z : Board} {ds tr} (h : Prefix b ds tr z)
    (a : active b.2) : active z.2 := by
  induction h with
  | nil => exact a
  | more _ _ ih =>
    apply ih
    simp only [applyStep]
    split
    · exact ⟨25,List.mem_cons_self,by decide⟩
    · exact a

variable (terms : Terms C)

abbrev Plays (s : State C) (r : Roll) := {t // t ∈ moves s.1.val r.1 r.2}

noncomputable def next (s : State C) (c : C) (r : Roll) (t : Plays s r) :
    Leaf (layout C) s r := by
  classical
  have val := turn_valid s.1.property.1 t.property
  have u := turn_unlocked t.property s.1.property.2.1
  let z := t.val.2
  by_cases f : finished z.swap
  · exact ⟨t.val,fun _ => t.property,.inl (terms.win s.2.1 c z.2),by simp⟩
  · exact ⟨t.val,fun _ => t.property,.inr (⟨z.swap,valid_swap val,u,f⟩,!s.2.1,c),
        by intro a ha; cases ha; rfl⟩

theorem played_out (s : State C) (r : Roll) (t : Plays s r)
    (endGame : finished t.val.2.swap) : ¬active t.val.2.1 := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp t.property).1
  have remains := opponent_still p (Classical.byContradiction
    (fun h => s.1.property.2.2 (.inr h)))
  exact endGame.resolve_left (fun h => h remains)

def tree {X : Type} (minimize : Bool) (base : X) : List X → Choice X
| [] => .leaf base
| x::xs => if minimize then .low (.leaf x) (tree minimize base xs)
           else .high (.leaf x) (tree minimize base xs)

/-- The harmless duplicated base leaf makes the tree total. -/
theorem tree_spec {X : Type} (f : X → ℝ) (p : Bool) (x : X) (l : List X) :
    let v := fold f (tree p x l)
    (∃ y ∈ x::l, v = f y) ∧
      (∀ y ∈ x::l, if p then v ≤ f y else f y ≤ v) := by
  induction l with
  | nil => simp [tree,fold]
  | cons a l ih =>
    obtain ⟨⟨y,hy,eq⟩,opt⟩ := ih
    have m : y ∈ x::a::l := by simp at hy ⊢; tauto
    cases p
    · simp only [tree,Bool.false_eq_true,if_false,fold] at *
      constructor
      · rcases max_choice (f a) (fold f (tree false x l)) with h|h
        · exact ⟨a,by simp,h⟩
        · exact ⟨y,m,h.trans eq⟩
      · intro b hb
        by_cases e : b=a
        · subst b; exact le_max_left _ _
        · exact le_max_of_le_right (opt b (by simpa [e] using hb))
    · simp only [tree,if_true,fold] at *
      constructor
      · rcases min_choice (f a) (fold f (tree true x l)) with h|h
        · exact ⟨a,by simp,h⟩
        · exact ⟨y,m,h.trans eq⟩
      · intro b hb
        by_cases e : b=a
        · subst b; exact min_le_left _ _
        · exact min_le_of_right_le (opt b (by simpa [e] using hb))

def base (s : State C) (r : Roll) : Plays s r :=
  let l := moves s.1.val r.1 r.2
  have ne : l ≠ [] := by
    intro h
    obtain ⟨x,hx⟩ := moves_exist s.1.val r.1 r.2
    change x ∈ l at hx
    rw [h] at hx
    contradiction
  ⟨l.head ne,List.head_mem ne⟩

noncomputable def choices (s : State C) (c : C) (r : Roll) : Choice (Leaf (layout C) s r) :=
  tree s.2.1 (next terms s c r (base s r))
    ((moves s.1.val r.1 r.2).attach.map (next terms s c r))

theorem all_actions (s : State C) (c : C) (r : Roll) (f : Leaf (layout C) s r → ℝ) :
    let z := fold f (choices terms s c r)
    (∃ t : Plays s r, z = f (next terms s c r t)) ∧
    ∀ t : Plays s r, if s.2.1 then z ≤ f (next terms s c r t)
                     else f (next terms s c r t) ≤ z := by
  unfold choices
  obtain ⟨⟨y,m,eq⟩,opt⟩ := tree_spec f s.2.1 (next terms s c r (base s r))
    ((moves s.1.val r.1 r.2).attach.map (next terms s c r))
  constructor
  · rcases List.mem_cons.mp m with e|h
    · exact ⟨base s r,by rw [eq,e]⟩
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact ⟨t,eq⟩
  · intro t
    exact opt _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩))

noncomputable def game : Game (layout C) := fun s =>
  let t := s.2.1
  let c := s.2.2
  let roll := Choice.leaf (Sum.inr (choices terms s c))
  let accept := Choice.leaf (Sum.inr (choices terms s (terms.accepted t c)))
  let pass := Choice.leaf (Sum.inl (terms.pass t c))
  if terms.canOffer t c then
    if t then .low roll (.high pass accept)
    else .high roll (.low pass accept)
  else roll

theorem values [Fintype C] : ∃! v, T (layout C) (game terms) v = v :=
  Arena.unique _ _

noncomputable def cubeless : Terms Unit where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win t _ loser := (if t then -1 else 1) * (Cube.factor loser false Cube.center : ℝ)

theorem cubeless_value : ∃! v, T (layout Unit) (game cubeless) v = v :=
  values cubeless

#print axioms all_actions
#print axioms cubeless_value
/-- Exponent zero is centered. Other levels carry a unique owner. -/
abbrev Capped (k : Nat) := Option (Fin k × Bool)
variable {k : Nat}

def decode : Capped k → Cube.Cube
| none => Cube.center
| some (j,t) => ⟨j.val+1,some t⟩

def accept (p : Bool) (c : Capped k) : Capped k :=
  if h : (decode c).exponent < k then some (⟨(decode c).exponent,h⟩,!p) else c

theorem accept_spec (p : Bool) (c : Capped k) (h : (decode c).exponent < k) :
    decode (accept p c) = Cube.take (decode c) p := by
  rw [accept,dif_pos h]; rfl

def eligible (p : Bool) (c : Capped k) : Bool :=
  decide ((decode c).exponent < k ∧ ((decode c).owner = none ∨ (decode c).owner = some p))

noncomputable def layer (k : Nat) (jacoby : Bool) (live : Bool → Nat → Bool)
    (award : Bool → Nat → ℝ) : Terms (Capped k) where
  canOffer p c := eligible p c && live p (Cube.stake (decode c))
  accepted := accept
  pass t c := award t (Cube.stake (decode c))
  win t c loser := award t (Cube.stake (decode c) * Cube.factor loser jacoby (decode c))

noncomputable def money (k : Nat) (jacoby : Bool) : Terms (Capped k) :=
  layer k jacoby (fun _ _ => true) (fun t n => if t then -(n:ℝ) else n)

noncomputable def matchLayer (k : Nat) (score : Cube.Score) (award : Bool → Nat → ℝ) :=
  layer k false (fun t stake => decide (¬Cube.crawford score ∧ stake < score.away t)) award

theorem match_offer (s : Cube.Score) (award : Bool → Nat → ℝ) (t : Bool) (c : Capped k) :
    (matchLayer k s award).canOffer t c = true ↔ Cube.Offer (decode c) t (some k) (some s) := by
  simp [matchLayer, layer, eligible, Cube.Offer]; tauto

theorem money_value (k : Nat) (jacoby : Bool) :
    ∃! v, T (layout (Capped k)) (game (money k jacoby)) v = v := values _

theorem match_layer_value (k : Nat) (s : Cube.Score) (award : Bool → Nat → ℝ) :
    ∃! v, T (layout (Capped k)) (game (matchLayer k s award)) v = v := values _

#print axioms money_value
#print axioms match_layer_value
end DoubleSix.Full
