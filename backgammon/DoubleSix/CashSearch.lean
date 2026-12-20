import DoubleSix.CashRaw
import Mathlib.Data.Nat.Pairing

/-! Search two integer parameters with decidable local tests. In the
compiled program the real game and the proof of termination are erased. -/
namespace DoubleSix.Cash.Code
variable {S : Type}

def cost (k : ℕ) : ℚ := 1 / ((k : ℚ)+1)
theorem cast_cost (k : ℕ) : (cost k : ℝ) = 1 / ((k:ℝ)+1) := by simp [cost]
theorem cost_pos (k : ℕ) : (0:ℝ) < cost k := by rw [cast_cost]; positivity

structure Job (S : Type) where
  keys : List S
  turn : S → Raw S
  side : Bool
  value : S → ℚ

namespace Job
variable (J : Job S)

def guard (n k : ℕ) := chargedQ J.turn J.side (cost k) n

def attempt (n k : ℕ) : Bool := J.keys.all fun s =>
  decide (-4 < J.guard n k s) && tests J.side J.value (J.guard n k) (J.turn s)

def found := ∃ z : ℕ, J.attempt z.unpair.1 z.unpair.2 = true

structure Sound (G : Game S) : Prop where
  covers : ∀ s, s ∈ J.keys
  link : ∀ s, real (J.turn s) = G s
  legal : Rules G
  least : IsLeast {x | step G J.side x = x} (liftQ J.value)
  inside : ∀ s, |liftQ J.value s| ≤ 3

variable {J} {G : Game S} (h : J.Sound G)

include h in
theorem Sound.edge (s : S) : -4 < liftQ J.value s := by
  linarith [(abs_le.mp (h.inside s)).1]

include h in
theorem Sound.test (n k : ℕ) : J.attempt n k = true ↔
    good G J.side (liftQ J.value) (charged G J.side (cost k) n) := by
  have eq : liftQ (J.guard n k) = charged G J.side (cost k) n :=
    charged_cast _ _ h.link _ _ _
  rw [← eq]
  simp only [attempt,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,tests_iff,h.link,
    good]
  have cut (s : S) : -4 < liftQ (J.guard n k) s ↔ -4 < J.guard n k s := by
    unfold liftQ
    norm_cast
  simp only [cut]
  exact ⟨fun y s => y s (h.covers s),fun y s _ => y s⟩

include h in
theorem Sound.complete [Finite S] : J.found := by
  obtain ⟨n,k,p⟩ := obtain_precision h.legal h.least h.edge
  refine ⟨Nat.pair n k,?_⟩
  rw [Nat.unpair_pair]
  exact (h.test n k).mpr (by rw [cast_cost]; exact p)

variable (J) (done : J.found)

def answer (done : J.found) := (Nat.find done).unpair

theorem pass (done : J.found) :
    J.attempt (J.answer done).1 (J.answer done).2 = true := Nat.find_spec done

structure Plan (S : Type) where
  turn : S → Raw S
  side : Bool
  value : S → ℚ
  n : ℕ
  k : ℕ

def solve (done : J.found) : Plan S :=
  ⟨J.turn,J.side,J.value,(J.answer done).1,(J.answer done).2⟩

variable {J}
noncomputable def Sound.proof (h : J.Sound G) (done : J.found) :
    Witness G J.side (liftQ J.value) :=
  funded h.legal h.least.1 (fun s => (h.edge s).le)
    (J.answer done).1 (cost (J.answer done).2) (cost_pos _)
    ((h.test _ _).mp (J.pass done))

theorem Sound.lift_guard (h : J.Sound G) (done : J.found) :
    liftQ (J.guard (J.answer done).1 (J.answer done).2) = (h.proof done).v :=
  charged_cast _ _ h.link _ _ _

#print axioms Sound.complete
#print axioms Sound.lift_guard
end Job
end DoubleSix.Cash.Code
