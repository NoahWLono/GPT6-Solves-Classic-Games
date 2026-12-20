import DoubleSix.Flat

/-! A finite set of strict root comparisons between nonnegative payoff
forms must hold at every sufficiently late score under the exposure test.
Identical forms can be included as weak equalities. -/
namespace DoubleSix.Series

theorem dot_monotone {a v w : Reward} (ha : Nonneg a)
    (h : ∀ j, Award j → v j ≤ w j) : dot a v ≤ dot a w := by
  have term (j) (hj : Award j) := mul_le_mul_of_nonneg_left (h j hj) (ha j hj)
  unfold dot
  repeat' first | apply add_le_add | exact term _ ⟨by decide,by decide⟩

def Certain (t : ℝ) (p : Reward × Reward) : Prop :=
  (∀ j, Award j → p.1 j = p.2 j) ∨ (Nonneg p.1 ∧ Nonneg p.2 ∧
    dot p.2 (fun j => t^j) < dot p.1 (fun j => t^j))

variable {H : Opening} {P : Reward} {t : ℝ}

theorem Exposure.compare (e : Exposure (weighted H t) (1/t^5))
    (s : Sequence H P) (root : Root H t) {c d : Reward} (hc : Nonneg c) (hd : Nonneg d)
    (win : dot d (fun j => t^j) < dot c (fun j => t^j)) :
    ∃ N, ∀ n, N ≤ n → dot d (window P n) < dot c (window P n) := by
  let r : Reward := fun j => t^j
  have pt := zero_lt_one.trans_le root.1
  have h0 : 0 < dot c r - dot d r := sub_pos.mpr win
  have hd0 := dot_nonneg hd (show Nonneg r from fun j _ => (pow_pos pt j).le)
  obtain ⟨ε,pe,m⟩ := exists_pos_mul_lt
    (mul_pos (div_pos zero_lt_one (pow_pos pt 5)) h0) (dot d r)
  obtain ⟨N,l,u,ll,_,w,h⟩ := e.close s root pe
  have q := (mul_le_mul_of_nonneg_left w hd0).trans_lt
    (m.trans_le (mul_le_mul_of_nonneg_right ll h0.le))
  rw [mul_comm (dot d r),sub_mul,mul_sub l] at q
  have margin : u * dot d r < l * dot c r :=
    lt_of_not_ge fun z => not_le_of_gt q (sub_le_sub_right z _)
  refine ⟨N,?_⟩
  intro n hn
  have a := dot_monotone hc (v:=fun j => l*r j)
    (w:=fun j => t^n * window P n j) (fun j g => (h n hn j g).1)
  have b := dot_monotone hd (v:=fun j => t^n * window P n j)
    (w:=fun j => u*r j) (fun j g => (h n hn j g).2)
  rw [dot_mul,dot_mul] at a b
  exact (mul_lt_mul_left (pow_pos pt n)).mp ((b.trans_lt margin).trans_le a)

theorem Exposure.stabilize (e : Exposure (weighted H t) (1/t^5))
    (s : Sequence H P) (root : Root H t) (tests : List (Reward × Reward))
    (h : ∀ p ∈ tests, Certain t p) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ tests, dot p.2 (window P n) ≤ dot p.1 (window P n) := by
  induction tests with
  | nil => exact ⟨0,by simp⟩
  | cons p rest ih =>
    obtain ⟨N,hN⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have q : ∃ M, ∀ n, M ≤ n → dot p.2 (window P n) ≤ dot p.1 (window P n) := by
      rcases h p List.mem_cons_self with ok|⟨h1,h2,g⟩
      · refine ⟨0,?_⟩
        intro n _
        unfold dot
        rw [ok 1 ⟨by decide,by decide⟩,ok 2 ⟨by decide,by decide⟩,
          ok 3 ⟨by decide,by decide⟩,ok 4 ⟨by decide,by decide⟩,
          ok 5 ⟨by decide,by decide⟩,ok 6 ⟨by decide,by decide⟩]
      obtain ⟨M,hM⟩ := e.compare s root h1 h2 g
      exact ⟨M,fun n hn => (hM n hn).le⟩
    obtain ⟨M,hM⟩ := q
    refine ⟨max N M,?_⟩
    intro n hn z hz
    rcases List.mem_cons.mp hz with rfl|g
    · exact hM n (le_trans (le_max_right _ _) hn)
    exact hN n (le_trans (le_max_left _ _) hn) z g

#print axioms Exposure.stabilize
end DoubleSix.Series
