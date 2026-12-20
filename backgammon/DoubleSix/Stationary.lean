import DoubleSix.Series

/-! A finite stationarity certificate. Each signed local optimality test is
linear in the six rewards for the fixed policy. If all tests pass at six
consecutive scores then they pass at all later scores. No spectral theorem,
nondegeneracy assumption, root isolation or limiting argument is needed. -/
namespace DoubleSix.Series

noncomputable def dot (c v : Reward) : ℝ :=
  c 1 * v 1 + c 2 * v 2 + c 3 * v 3 + c 4 * v 4 + c 5 * v 5 + c 6 * v 6

theorem dot_ext {v w : Reward} (c : Reward) (e : ∀ i, Award i → v i = w i) :
    dot c v = dot c w := by
  unfold dot
  rw [e 1 ⟨by decide,by decide⟩,e 2 ⟨by decide,by decide⟩,
    e 3 ⟨by decide,by decide⟩,e 4 ⟨by decide,by decide⟩,
    e 5 ⟨by decide,by decide⟩,e 6 ⟨by decide,by decide⟩]

theorem dot_add (c v w : Reward) :
    dot c (fun j => v j + w j) = dot c v + dot c w := by
  simp only [dot,mul_add]
  ac_rfl

theorem dot_mul (c v : Reward) (s : ℝ) :
    dot c (fun j => s * v j) = s * dot c v := by
  simp only [dot,mul_add]
  simp only [mul_left_comm _ s]

theorem interchange (c h : Reward) (V : ℕ → Reward) :
    dot c (fun k => dot h (fun j => V j k)) = dot h (fun j => dot c (V j)) := by
  conv => rhs; rw [dot]
  simp only [← dot_mul,← dot_add]
  rfl

theorem dot_nonneg {h v : Reward} (hh : ∀ j, Award j → 0 ≤ h j)
    (hv : ∀ j, Award j → 0 ≤ v j) : 0 ≤ dot h v := by
  have term (i) (w : Award i) := mul_nonneg (hh i w) (hv i w)
  unfold dot
  repeat' first | apply add_nonneg | exact term _ ⟨by decide,by decide⟩

variable {ι : Type*}

/-- Arbitrary family of weak comparisons, signed so that nonnegative is good. -/
def Pass (L : ι → Reward) (v : Reward) : Prop := ∀ i, 0 ≤ dot (L i) v

theorem closed {L : ι → Reward} {h : Reward} (hh : ∀ j, Award j → 0 ≤ h j)
    {V : ℕ → Reward} (hv : ∀ j, Award j → Pass L (V j))
    {w : Reward} (he : ∀ k, Award k → w k = dot h (fun j => V j k)) : Pass L w := by
  intro i
  rw [dot_ext (L i) he,interchange]
  exact dot_nonneg hh fun j a => hv j a i

variable {H : Opening} {P : ℕ → ℝ}

theorem Sequence.stationary (s : Sequence H P) {L : ι → Reward} {h : Reward}
    (hh : ∀ j, Award j → 0 ≤ h j) (valid : ∀ v, Pass L v → H v = dot h v)
    {N : ℕ} (hN : 0 < N) (seed : ∀ i, N ≤ i → i < N+6 → Pass L (window P i)) :
    ∀ i, N ≤ i → Pass L (window P i) ∧ P i = dot h (window P i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    suffices p : Pass L (window P i) from
      ⟨p,(s.step (hN.trans_le hi)).trans (valid _ p)⟩
    by_cases g : i < N+6
    · exact seed i hi g
    have prev (j) (a : Award j) := ih (i-j) (by unfold Award at a; omega)
      (by unfold Award at a; omega)
    apply closed (V:=fun j => window P (i-j)) hh (fun j a => (prev j a).1)
    intro k a
    change P (i-k) = _
    rw [(prev k a).2]
    apply dot_ext
    intro j _
    simp only [window,Nat.sub_sub,Nat.add_comm j k]

#print axioms Sequence.stationary
end DoubleSix.Series
