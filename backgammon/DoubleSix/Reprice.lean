import DoubleSix.Frozen

namespace DoubleSix.Frozen
open DoubleSix.Arena DoubleSix.Rules DoubleSix.Rational DoubleSix.Full

variable {C : Type} (t : Terms C) (f : ℝ → ℝ)

def Keeps (t : Terms C) (f : ℝ → ℝ) :=
  (∀ p c z, f (t.win p c z) = t.win p c z) ∧ (∀ p c, f (t.pass p c) = t.pass p c)

variable {t f}

theorem replace_next (h : Keeps t f) (v : State C → ℝ) (s : State C) (c : C)
    (d : Roll) (a : Plays s d) :
    (next t s c d a).target.elim f v = pay _ v (next t s c d a) := by
  by_cases y : finished a.val.2.swap
  · simp [next,y,pay,h.1]
  simp [next,y,pay]

def legalPrice (f : ℝ → ℝ) (v : State C → ℝ) {s : State C} :
    Plan (layout C) s → Prop
  | .inl z => f z = z
  | .inr a => ∀ d, All (fun b => b.target.elim f v = pay _ v b) (a d)

theorem legal_roll (h : Keeps t f) (v : State C → ℝ) (s : State C) (c : C) :
    legalPrice f v (s:=s) (.inr (choices t s c)) := by
  intro d
  unfold choices
  apply tree_all
  · exact replace_next h _ _ _ _ _
  · intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact replace_next h _ _ _ _ a

theorem frozen_turn (h : Keeps t f) (v : State C → ℝ) (p q : Policy (layout C))
    (s : State C) :
    action f v (resolve _ (Full.game t) p q s) = expect _ v (resolve _ (Full.game t) p q s) := by
  have ok : All (legalPrice f v) (Full.game t s) := by
    have a := legal_roll h v s s.2.2
    have b := legal_roll h v s (t.accepted s.2.1 s.2.2)
    have c := h.2 s.2.1 s.2.2
    unfold Full.game
    dsimp only
    split
    · split <;> exact ⟨a,c,b⟩
    · exact a
  have a := picked (p.pre s) (q.pre s) ok
  unfold resolve
  cases e : pick (p.pre s) (q.pre s) (Full.game t s) with
  | inl z => rw [e] at a; exact a
  | inr u =>
    rw [e] at a
    let b : (d : Roll) → Leaf (layout C) s d := fun d =>
      pick (p.postRoll s (.inr u) d) (q.postRoll s (.inr u) d) (u d)
    have eq (d : Roll) : (b d).target.elim f v = pay _ v (b d) := picked _ _ (a d)
    change avg Bear.rolls (fun d => (b d).target.elim f v) = mean (fun d => pay _ v (b d))
    simp only [avg,eq,Bear.mass.1,mean]
    norm_num

/-- Choose a single physical strategy pair and initial checker decisions.
Every repricing fixing all legal exits has the original value under that pair. -/
theorem freeze {k : ℕ} (t : Terms (Capped k)) :
    ∃ m : Path (layout (Capped k)), ∀ f, Keeps t f → readout m f = openingValue t := by
  let v := value _ (Full.game t)
  let p := optimal (layout (Capped k)) v true
  let q := optimal (layout (Capped k)) v false
  let s := fun d : Roll => (initial,decide (d.1 < d.2),(none:Capped k))
  have op (d : Roll) := (all_actions t (s d) none d (pay _ v)).1
  choose a ea using op
  let m : Path (layout (Capped k)) :=
    ⟨resolve _ (Full.game t) p q,fun d => (next t (s d) none d (a d)).target⟩
  refine ⟨m,?_⟩
  intro f h
  have u : run m f = v := by
    apply unique_run
    intro i
    change action f v (resolve _ (Full.game t) p q i) = v i
    rw [frozen_turn h,← resolved_game]
    exact le_antisymm (low_step _ _ p q rfl i) (high_step _ _ p q rfl i)
  have z (d : Roll) : (m.start d).elim f v = first t d :=
    (replace_next h v (s d) none d (a d)).trans (ea d).symm
  simp only [readout,avg,u,z,openingValue,Cube.opening_mass.2.1]
  norm_num

#print axioms linear
#print axioms bounds
#print axioms rational
#print axioms freeze
end DoubleSix.Frozen
