import DoubleSix.CashWhole

/-! An absolute payment weighted by q^k for k accepted doubles.
The reserve spends at most one of its slots per turn, with at most
one acceptance in the entire turn. -/
namespace DoubleSix.Cash
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}

def limited (b : Bool) : Tree S → Prop
| .pay x => |x| ≤ 3
| .next _ => True
| .fork _ l r | .toss _ l r => limited b l ∧ limited b r
| .raise t => b=true ∧ limited false t

theorem unraised {t : Tree S} (h : plain t) (b : Bool) : limited b t := by
  induction t with
  | pay _ => exact h.2
  | next _ => trivial
  | fork _ _ _ x y | toss _ _ _ x y => exact ⟨x h.1,y h.2⟩
  | raise _ _ => exact h.elim

theorem Board.once (j : Bool) (s : Unlimited.Node) : limited true (table j s) := by
  rw [table]
  split
  · exact ⟨unraised (plain_roll _ _) _,by simp [limited,abs_signed],
        rfl,unraised (plain_roll _ _) _⟩
  exact unraised (plain_roll _ _) _

def bump (x : ℝ) (b : Bool) := if b then x else 1
theorem bump_ge {x : ℝ} (h : 1 ≤ x) (b : Bool) : 1 ≤ bump x b := by
  cases b
  · exact le_rfl
  exact h

namespace Witness
variable (w : Witness G i a) (τ : Actor S D) (q K : ℝ)

def exposure : Price S Mode D := fun s c _ =>
  match c with
  | none => K*(a s-w.v s)
  | some m => 3*q^m

theorem exposure_pos (pq : 0 ≤ q) (pk : 0 ≤ K) :
    0 ≤ (w.exposure q K : Price S Mode D) := by
  intro s c d
  cases c with
  | none => exact mul_nonneg pk (sub_nonneg.mpr (w.lower s))
  | some m => exact mul_nonneg (by norm_num) (pow_nonneg pq m)

theorem final_slot (t : Tree S) (h : valid t) (e : quiet i t) (d : D) :
    one i w.actor τ q abs (w.exposure q K) t (some 0) d ≤ 3 := by
  induction t generalizing d with
  | pay _ => exact h.2
  | next s => simp [one,actor,watch,exposure]
  | fork p l r x y =>
    simp only [one,actor,watch,decideAt]
    by_cases m : p=i
    · rw [if_pos m,play,Prob.use_left]
      exact x h.1 e.1 _
    exact Prob.upper _ (x h.1 e.1 _) (y h.2 (e.2 m) _)
  | toss p l r x y =>
    simp only [one,actor,watch]
    exact p.upper (x h.1 e.1 _) (y h.2 e.2 _)
  | raise _ _ => exact e.elim

theorem slot (pq : 1 ≤ q) (m : ℕ) (b : Bool) (t : Tree S) (h : limited b t) (d : D) :
    one i w.actor τ q abs (w.exposure q K) t (some (m+1)) d ≤ bump q b*(3*q^m) := by
  have p : 0 ≤ q := zero_le_one.trans pq
  have z (b : Bool) : 3*q^m ≤ bump q b*(3*q^m) :=
    le_mul_of_one_le_left (by positivity) (bump_ge pq b)
  induction t generalizing b d with
  | pay x =>
    exact (show |x| ≤ 3 from h).trans
      ((le_mul_of_one_le_right (by norm_num) (one_le_pow₀ pq)).trans (z b))
  | next s => exact z b
  | fork _ _ _ x y | toss _ _ _ x y =>
    simp only [one,actor,watch]
    exact Prob.upper _ (x _ h.1 _) (y _ h.2 _)
  | raise t x =>
    change b=true ∧ limited false t at h
    obtain ⟨rfl,a⟩ := h
    simp only [one,actor,watch,bump,if_true]
    exact mul_le_mul_of_nonneg_left (by simpa [bump] using x false a (τ.update d (.raise t) true)) p

#print axioms Board.once
#print axioms slot
end Witness
end
end DoubleSix.Cash
