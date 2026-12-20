import DoubleSix.StaticLimit

/-! A monotone update in rank order. Reading earlier ranks immediately
has an exact mathematical meaning independent of a particular loop. -/
namespace DoubleSix.RankSweep
open Function
noncomputable section
variable {S : Type} (r : S → ℕ) (T : (S → ℝ) → S → ℝ)

def pick (x y : S → ℝ) (s t : S) := if r t < r s then y t else x t
def stage (x y : S → ℝ) (s : S) := T (pick r x y s) s
def sweep (x : S → ℝ) (s : S) := (stage r T x)^[r s+1] x s

theorem diagonal (x : S → ℝ) : stage r T x x = T x := by
  funext s
  have h : pick r x x s = x := by funext t;simp [pick]
  rw [stage,h]

theorem stabilizes (x : S → ℝ) (k : ℕ) :
    ∀ (s : S), r s < k → ∀ (n m : ℕ), k ≤ n → k ≤ m → ∀ y z,
       (stage r T x)^[n] y s = (stage r T x)^[m] z s := by
  induction k with
  | zero => intro s h;omega
  | succ k ih =>
    intro s hs n m a b y z
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have e : pick r x ((stage r T x)^[n] y) s = pick r x ((stage r T x)^[m] z) s := by
          funext t
          unfold pick
          split
          · exact ih t (by omega) n m (by omega) (by omega) y z
          exact rfl
        rw [iterate_succ_apply',iterate_succ_apply',stage,e]
        rfl

theorem equation (x : S → ℝ) : sweep r T x = stage r T x (sweep r T x) := by
  funext s
  have e : pick r x ((stage r T x)^[r s] x) s = pick r x (sweep r T x) s := by
    funext t
    unfold pick
    split
    · exact stabilizes r T x (r t+1) t (by omega) (r s) (r t+1) (by omega) le_rfl x x
    exact rfl
  change (stage r T x)^[r s + 1] x s = _
  rw [iterate_succ_apply',stage,e]
  rfl

variable {T} (h : Monotone T) {x y u v : S → ℝ}
include h

theorem increases (a : x ≤ y) (b : u ≤ v) : stage r T x u ≤ stage r T y v := by
  intro s
  apply h _ s
  intro t
  unfold pick
  split
  · exact b t
  exact a t

theorem from_below (a : y ≤ stage r T x y) : y ≤ sweep r T x := by
  have m : Monotone (stage r T x) := fun _ _ b => increases r h le_rfl b
  intro s
  exact (m.monotone_iterate_of_le_map a (Nat.zero_le (r s+1)) s).trans_eq
    (stabilizes r T x _ s (Nat.lt_succ_self (r s)) _ _ le_rfl le_rfl y x)

theorem from_above (a : stage r T x y ≤ y) : sweep r T x ≤ y := by
  have m : Monotone (stage r T x) := fun _ _ b => increases r h le_rfl b
  intro s
  exact le_trans (stabilizes r T x _ s (Nat.lt_succ_self (r s)) _ _ le_rfl le_rfl x y).le
    (m.antitone_iterate_of_map_le a (Nat.zero_le _) s)

theorem monotone : Monotone (sweep r T) :=
  fun a _ le => from_below r h ((equation r T a).le.trans (increases r h le le_rfl))

theorem improve (a : T x ≤ x) : sweep r T x ≤ T x := by
  have k := from_above r h ((diagonal r T x).le.trans a)
  exact (equation r T x).le.trans ((increases r h le_rfl k).trans (diagonal r T x).le)

theorem raise (a : x ≤ T x) : x ≤ sweep r T x := from_below r h (a.trans (diagonal r T x).ge)

theorem post (a : x ≤ sweep r T x) : sweep r T x ≤ T (sweep r T x) :=
  (equation r T x).le.trans ((increases r h a le_rfl).trans (diagonal r T _).le)

theorem fixed : sweep r T x=x ↔ T x=x := by
  constructor
  · intro e
    have q := equation r T x
    rw [e,diagonal] at q
    exact q.symm
  intro e
  exact le_antisymm ((improve r h e.le).trans e.le) (raise r h e.ge)

#print axioms equation
#print axioms fixed
#print axioms improve
end
end DoubleSix.RankSweep
