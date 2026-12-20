import DoubleSix.Premium
import DoubleSix.Mirror

/-! Enclose both owned rights in every real solution, on any
closed subgame specified by a minimum number of men borne off. -/
namespace DoubleSix.Owned
open DoubleSix.Rules DoubleSix.Unlimited DoubleSix.Arena DoubleSix.Full
open DoubleSix.Premium
open DoubleSix.Bear (rolls mass sum_mono)

def Tray (k : ℕ) (b : Board) := k ≤ b.1.count 0 ∧ k ≤ b.2.count 0
def limit (k : ℕ) : ℝ := if k = 0 then 3 else 1

variable {k : ℕ} {b z : Board} {j : Bool} {x : Node → ℝ}

theorem step (h : Tray k b) {d p : ℕ} (a : Allows b d p) :
    Tray k (applyStep b d p) := by
  obtain ⟨hd,_,_,hp,lim,_,_⟩ := a
  have np : 0 ≠ p := by omega
  have nq : 0 ≠ 25-(p-d) := by omega
  refine ⟨?_,?_⟩
  · simp only [applyStep,List.count_cons,List.count_erase_of_ne np]
    exact h.1.trans (Nat.le_add_right _ _)
  · simp only [applyStep]
    split
    · simp only [List.count_cons,List.count_erase_of_ne nq]
      exact h.2.trans (Nat.le_add_right _ _)
    · exact h.2

theorem preserve_prefix {ds tr} (h : Tray k b) (m : Prefix b ds tr z) : Tray k z := by
  induction m with
  | nil => exact h
  | more a _ ih => exact ih (step h a)

theorem preserve {d e tr} (h : Tray k b) (m : (tr,z) ∈ moves b d e) : Tray k z := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp m).1
  exact preserve_prefix h p

theorem credit (h : Tray k z) (p : Bool) (c : Rights) : regular.win p c z.2 ≤ limit k := by
  by_cases e : k = 0
  · rw [limit,if_pos e]
    have a := (unit_bound false).2 p c z.2
    unfold regular Executable.terms
    dsimp
    exact_mod_cast a.2
  have t : 0 ∈ z.2 := List.count_pos_iff.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero e) h.2)
  cases p <;> norm_num [limit,e,regular,Executable.terms,unitRoll,Cube.factor,t]

theorem ceiling (s : Node) (h : Tray k s.1.val) (g : Node → ℝ)
    (top : ∀ v, Tray k v.1.val → g v ≤ limit k) : R false g s ≤ limit k := by
  let X (r : Roll) := fold (pay _ g) (choices regular s s.2.2 r)
  have each (r : Roll) : X r ≤ limit k := by
    obtain ⟨⟨m,em⟩,_⟩ := all_actions regular s s.2.2 r (pay _ g)
    have safe := preserve h (tr:=m.val.1) (z:=m.val.2) m.property
    apply em.le.trans
    by_cases done : finished m.val.2.swap
    · simp only [next,dif_pos done,pay,Sum.elim_inl,id]
      exact credit safe _ _
    · simp only [next,dif_neg done,pay,Sum.elim_inr]
      exact top _ ⟨safe.2,safe.1⟩
  have sum (l : List Roll) : (l.map X).sum ≤ l.length * limit k := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      linarith [each r]
  have z := sum rolls
  rw [mass.1] at z
  push_cast at z
  change (rolls.map X).sum / 36 ≤ limit k
  linarith

theorem high (fx : F j x = x) (s : Node) (h : Tray k s.1.val) : owns false x s ≤ limit k := by
  classical
  let g (v : Node) := if Tray k v.1.val then limit k else owns false x v
  have top (v : Node) (t : Tray k v.1.val) : g v ≤ limit k := by simp [g,t]
  have q : owns false x ≤ g := by
    apply Premium.compare
    intro v bad
    by_cases t : Tray k v.1.val
    · have a := control j fx v
      rw [show g v = limit k from if_pos t] at bad ⊢
      refine ⟨?_,ceiling v t g top⟩
      split at a
      · exact a.1.le
      · have z : 1 ≤ limit k := by unfold limit; split <;> norm_num
        have no : min 1 (2*owns true x v) < owns false x v :=
          lt_of_le_of_lt ((min_le_left _ _).trans z) bad
        exact (le_max_iff.mp a.1.le).resolve_right (not_le_of_gt no)
    · simp [g,t] at bad
  exact (q s).trans (top s h)

theorem bounds (fx : F j x = x) (v : Position) (h : Tray k v.val) (p i : Bool) :
    -limit k ≤ x (v,p,some i) ∧ x (v,p,some i) ≤ limit k := by
  have u := high fx (v,p,none) h
  have r : F j (Mirror.reverse x) = Mirror.reverse x := by rw [Mirror.commute,fx]
  have l := high r (v,!p,none) h
  change -x (v,!(!p),some true) ≤ limit k at l
  rw [Bool.not_not] at l
  have m := (hull j fx (v,p,none)).1
  change x (v,p,some true) ≤ x (v,p,some false) at m
  change x (v,p,some false) ≤ limit k at u
  cases i <;> constructor <;> linarith

#print axioms bounds
end DoubleSix.Owned
