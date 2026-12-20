import DoubleSix.PostScores
import DoubleSix.Reprice

/-! A rational polynomial of degree at most six cuts out the
standard post-Crawford price parameter. Its fifth coefficient vanishes.
No assumption of eventual stationarity or of rationality of the
parameter is used. -/
namespace DoubleSix.Sextic
open DoubleSix.Frozen DoubleSix.Series DoubleSix.Boundary

noncomputable def atom (t : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if x = t^j then 1 else 0

noncomputable def total (w : ℕ → ℝ) (q : ℕ → ℝ) :=
  w 1 * q 1 + w 2 * q 2 + w 3 * q 3 + w 4 * q 4 + w 6 * q 6

noncomputable def bundle (t : ℝ) (w : ℕ → ℝ) (x : ℝ) :=
  total w (fun j => atom t j x)

variable {S : Type} {G : Arena.Layout S} [Fintype S] (m : Path G)

theorem charge (t : ℝ) (w : ℕ → ℝ) :
    readout m (bundle t w) = total w (fun j => readout m (atom t j)) := by
  have add (f g : ℝ → ℝ) : readout m (fun x => f x + g x) = readout m f + readout m g := by
    simpa using linear m 1 1 f g
  have smul (a : ℝ) (f : ℝ → ℝ) :
      readout m (fun x => a * f x) = a * readout m f := by
    simpa using linear m a 0 f f
  unfold bundle total
  rw [add,add,add,add,smul,smul,smul,smul,smul]

variable {t : ℝ}
def possible (j : ℕ) : Prop := j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6

theorem separate (h : 1 < t) (w : ℕ → ℝ) {j : ℕ} (hj : possible j) :
    bundle t w (t^j) = w j := by
  rcases hj with rfl|rfl|rfl|rfl|rfl <;>
    simp only [bundle,total,atom,pow_right_inj₀ (zero_lt_one.trans h) h.ne',
      if_true,if_false,Nat.reduceEqDiff,mul_one,mul_zero,zero_add,add_zero]

theorem none_here (t : ℝ) (w) (x) (h : ∀ j, possible j → x ≠ t^j) :
    bundle t w x = 0 := by
  have vanish (j) (u : possible j) : atom t j x = 0 := if_neg (h j u)
  simp only [bundle,total,vanish 1 (by unfold possible; decide),vanish 2 (by unfold possible; decide),
    vanish 3 (by unfold possible; decide),vanish 4 (by unfold possible; decide),
    vanish 6 (by unfold possible; decide),mul_zero,add_zero]

theorem fixed (h : 1 < t) : Keeps (terms (fun j => t^j)) (bundle t (fun j => t^j)) := by
  constructor
  · intro p c l
    cases p
    · apply separate h
      unfold points stake Cube.factor possible
      split_ifs <;> decide
    · exact none_here _ _ _ fun j _ => (pow_pos (zero_lt_one.trans h) j).ne
  · intro p c
    exact separate h _ (j:=1) (Or.inl rfl)

theorem normalized (h : 1 < t) :
    total (fun _ => 1) (fun j => readout m (atom t j)) ≤ 1 := by
  rw [← charge]
  apply (bounds m _).2
  intro x
  by_cases a : ∃ j, possible j ∧ x = t^j
  · obtain ⟨j,hj,rfl⟩ := a
    rw [separate h _ hj]
    exact ⟨zero_le_one,le_rfl⟩
  rw [none_here _ _ _ (fun j hj e => a ⟨j,hj,e⟩)]
  exact ⟨le_rfl,zero_le_one⟩

theorem probabilities (t : ℝ) :
    ∃ q : ℕ → ℚ, ∀ j, 0 ≤ q j ∧ (q j:ℝ) = readout m (atom t j) := by
  have ok (j) : Rational.RatValue (readout m (atom t j)) := by
    apply rational
    intro x
    unfold atom
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  choose q eq using ok
  refine ⟨q,fun j => ⟨?_,eq j⟩⟩
  have hu : ∀ x, 0 ≤ atom t j x ∧ atom t j x ≤ 1 := by
    intro x
    unfold atom
    split <;> norm_num
  have p := (bounds m hu).1
  rw [← eq] at p
  exact_mod_cast p

theorem polynomial (ht : Root H t) :
    ∃ q : ℕ → ℚ, (∀ j, 0 ≤ q j) ∧
      q 1 + q 2 + q 3 + q 4 + q 6 ≤ 1 ∧
      t * q 1 + t^2 * q 2 + t^3 * q 3 + t^4 * q 4 + t^6 * q 6 = 1 := by
  have h : 1 < t := lt_of_le_of_ne ht.1 (by
    intro e
    subst t
    linarith [ht.2,law.unit])
  obtain ⟨m,eq⟩ := freeze (terms (fun j => t^j))
  obtain ⟨q,hq⟩ := probabilities m t
  have hit := eq _ (fixed h)
  rw [charge] at hit
  have replace (j) := (hq j).2.symm
  have bound := normalized m h
  simp only [total,replace,one_mul] at bound
  refine ⟨q,fun j => (hq j).1,by exact_mod_cast bound,?_⟩
  simpa only [total,replace,pow_one] using hit.trans ht.2

#print axioms polynomial
end DoubleSix.Sextic
