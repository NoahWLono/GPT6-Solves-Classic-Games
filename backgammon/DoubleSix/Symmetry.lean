import DoubleSix.Relabel
import DoubleSix.Transport

/-! Board permutations preserve values, including both limits for an
unbounded cube. A reward may depend on the loser's multiset only. -/
namespace DoubleSix.Rules

theorem Perm.valid {n : ℕ} {b c : Board} (h : Perm b c) : Valid n b ↔ Valid n c := by
  simp only [Valid,h.1.length_eq,h.2.length_eq,h.1.mem_iff,h.2.mem_iff]

theorem Perm.live {b c : Board} (h : Perm b c) : finished b ↔ finished c := by
  simp only [finished,active,h.1.mem_iff,h.2.mem_iff]

theorem Perm.unlock {b c : Board} (h : Perm b c) : unlocked b ↔ unlocked c := by
  simp only [unlocked,h.1.mem_iff,h.2.mem_iff,allows_perm h,allows_perm h.swap]

theorem factor_perm {a b : Side} (h : a.Perm b) (j : Bool) (c : Cube.Cube) :
    Cube.factor a j c = Cube.factor b j c := by
  simp only [Cube.factor,List.any_eq_true,h.mem_iff]
end DoubleSix.Rules

namespace DoubleSix.Symmetry
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Transport
open DoubleSix.Bear (rolls)
open Filter Topology Function

variable {C : Type}

def Invisible (r : Terms C) := ∀ p c a b, List.Perm a b → r.win p c a = r.win p c b

def Invariant {X : Type} (x : State C → X) :=
  ∀ (a b : Position), Perm a.val b.val → ∀ p c, x (a,p,c) = x (b,p,c)

variable {r : Terms C} {x : State C → ℝ}

theorem leaf_transfer (vis : Invisible r) (inv : Invariant x)
    {a b : Position} (h : Perm a.val b.val) (p : Bool) (c : C) (z : Roll)
    (t : Plays (a,p,c) z) :
    ∃ u : Plays (b,p,c) z,
      pay _ x (next r (a,p,c) c z t) = pay _ x (next r (b,p,c) c z u) := by
  obtain ⟨w,hw,g⟩ := change_turn h (tr:=t.val.1) (z:=t.val.2) t.property
  let u : Plays (b,p,c) z := ⟨(t.val.1,w),hw⟩
  refine ⟨u,?_⟩
  have v : Perm t.val.2 u.val.2 := g
  by_cases e : finished t.val.2.swap
  · have f := v.swap.live.mp e
    simp only [next,e,f,dif_pos,pay,Sum.elim_inl,id]
    exact vis _ _ _ _ v.2
  · have f := mt v.swap.live.mpr e
    simp only [next,e,f,dif_neg,pay,Sum.elim_inr]
    exact inv _ _ v.swap _ _

theorem best (vis : Invisible r) (inv : Invariant x) {a b : Position}
    (h : Perm a.val b.val) (p : Bool) (c : C) (z : Roll) :
    fold (pay _ x) (choices r (a,p,c) c z) = fold (pay _ x) (choices r (b,p,c) c z) := by
  obtain ⟨⟨t,et⟩,opt⟩ := all_actions r (a,p,c) c z (pay _ x)
  obtain ⟨⟨u,eu⟩,op⟩ := all_actions r (b,p,c) c z (pay _ x)
  obtain ⟨w,ew⟩ := leaf_transfer vis inv h p c z t
  obtain ⟨v,ev⟩ := leaf_transfer vis inv h.symm p c z u
  have l := opt v
  have g := op w
  rw [← ew,← et] at g
  rw [← ev,← eu] at l
  cases p
  · exact le_antisymm g l
  · exact le_antisymm l g

theorem roll_eq (vis : Invisible r) (inv : Invariant x) {a b : Position}
    (h : Perm a.val b.val) (p : Bool) (c : C) :
    roll r x a p c = roll r x b p c := by
  unfold roll post
  simp only [Sum.elim_inr,best vis inv h]

theorem step (vis : Invisible r) (inv : Invariant x) : Invariant (T _ (game r) x) := by
  intro a b h p c
  rw [formula,formula,roll_eq vis inv h,roll_eq vis inv h]

theorem iter {f : (State C → ℝ) → State C → ℝ} (pres : ∀ {x}, Invariant x → Invariant (f x))
    (inv : Invariant x) (n : ℕ) : Invariant (f^[n] x) := by
  induction n with
  | zero => exact inv
  | succ n ih => rw [iterate_succ_apply']; exact pres ih

theorem limit {xs : ℕ → State C → ℝ} (inv : ∀ i, Invariant (xs i))
    (conv : Tendsto xs atTop (𝓝 x)) : Invariant x := by
  intro a b h p c
  have left := tendsto_pi_nhds.mp conv (a,p,c)
  have right := tendsto_pi_nhds.mp conv (b,p,c)
  apply tendsto_nhds_unique left
  exact right.congr (fun i => (inv i a b h p c).symm)

theorem value_eq [Fintype C] (vis : Invisible r) : Invariant (value _ (game r)) := by
  apply limit _ (Stochastic.block_converges (contraction _ (game r)) 0)
  intro n
  rw [← iterate_mul]
  exact iter (step vis) (fun _ _ _ _ _ => rfl) _

theorem layer (k : ℕ) (j : Bool) (live : Bool → ℕ → Bool) (award : Bool → ℕ → ℝ) :
    Invariant (value _ (game (Full.layer k j live award))) := by
  apply value_eq
  intro p c a b h
  simp only [Full.layer,factor_perm h]

open Unlimited

theorem normalize_step (j : Bool) {u : Node → ℝ} (inv : Invariant u) :
    Invariant (F j u) := by
  have h : Invariant (R j u) := by
    apply step _ inv
    intro p c a b g
    simp only [Executable.terms,unitRoll,factor_perm g]
  intro a b g p c
  simp only [F,mayOffer,afterTake,h a b g]

theorem extremes (j : Bool) {a b : Node → ℝ}
    (e : Extrema.Envelope (F j) (fun _ => -3) (fun _ => 3) a b) :
    Invariant a ∧ Invariant b :=
  ⟨limit (fun n => iter (normalize_step j) (fun _ _ _ _ _ => rfl) n) e.lower,
   limit (fun n => iter (normalize_step j) (fun _ _ _ _ _ => rfl) n) e.upper⟩

#print axioms layer
#print axioms extremes
end DoubleSix.Symmetry
