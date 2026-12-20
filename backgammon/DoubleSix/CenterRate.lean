import DoubleSix.CenterFinite

/-! A centered cube has two different first-take orientations. At
each parity select the extremal price using the prospective final
owner, which depends on the player making the first offer. -/
namespace DoubleSix.Center
open Cash Cash.Pivot.Whole CapParity
open DoubleSix.Enumerate (Fifteen)
open Filter Topology
noncomputable section

/-- b is the parity of n, the number of additional takes available
after the first one. For odd n the offerer will own at the cap. -/
def finalOwner (b p : Bool) := if b then p else !p

theorem owner (p : Bool) (n : ℕ) :
    last (!p) n = finalOwner (last false n) p := by
  cases p
  · rw [opposite]
    cases last false n <;> rfl
  change last false n = finalOwner (last false n) true
  cases last false n <;> rfl

def endQuote (j b : Bool) (s : State) : ℝ :=
  let i := finalOwner b s.2.1
  signed i (ref j i (owned s))

def limit (j b : Bool) := price j (endQuote j b)
def radius (j : Bool) (size : Fifteen) (n : ℕ) :=
  max (error (Cash.Pivot.Whole.index j size false) n) (error (Cash.Pivot.Whole.index j size true) n)

theorem radius_zero (j : Bool) (size : Fifteen) :
    Tendsto (fun n => (radius j size n : ℝ)) atTop (𝓝 0) := by
  simpa only [radius,Rat.cast_max,max_self] using
    (decays (Cash.Pivot.Whole.index j size false)).max (decays (Cash.Pivot.Whole.index j size true))

theorem take_bound (j : Bool) (size : Fifteen) (n : ℕ) (s : State) :
    |paid j n s-endQuote j (last false n) s| ≤ (radius j size n : ℝ) := by
  let i := finalOwner (last false n) s.2.1
  obtain ⟨l,u⟩ := ordinary_cap j size i (center s) (!s.2.1) n (owner _ _)
  have h : (value j size i (loc (center s) (!s.2.1)) : ℝ) = ref j i (owned s) :=
    congrFun (real_value j size i) _
  rw [h] at l u
  change |paid j n s - signed i (ref j i (owned s))| ≤ _
  have e : |paid j n s - signed i (ref j i (owned s))| =
      |ref j i (owned s) - signed i (paid j n s)| := by
    generalize i = p
    cases p
    · exact abs_sub_comm _ _
    simp [signed,sub_neg_eq_add,add_comm]
  rw [e,paid,abs_of_nonneg l]
  apply u.trans
  simp only [radius,Rat.cast_max]
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _

theorem estimate (j : Bool) (size : Fifteen) (n : ℕ) (s : State) :
    |start j n s - limit j (last false n) s| ≤ 2*(radius j size n : ℝ) := by
  have p := (abs_nonneg _).trans (take_bound j size n s)
  rw [cap_price]
  exact stable j _ _ (by positivity) (fun t =>
    mul_le_mul_of_nonneg_left (take_bound j size n t) (by norm_num)) s

#print axioms estimate
#print axioms radius_zero
end
end DoubleSix.Center
