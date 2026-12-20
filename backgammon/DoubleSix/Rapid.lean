import DoubleSix.Tempo

namespace DoubleSix.Rules.Stride
variable {b : Board} {n : Nat}

theorem bar_three (no : ¬mobile b) (bar : 25 ∈ b.1) (other : 25 ∈ b.2)
    (h : ready b) : lowers b 3 := by
  obtain ⟨d,hd,p,a⟩ := h
  have eq := a.2.2.2.2.2.1 bar
  subst p
  simp [progressDie] at hd
  rcases hd with rfl|rfl
  · exact entering a (.inl other)
  · exact False.elim (no ⟨_,a⟩)

theorem pick (v : Valid n b) (g : good b) (live : ¬finished b) :
    (∃ d, lowers b d) ∨ (¬mobile b ∧ ∃ d, lowers b.swap d) := by
  by_cases a : mobile b
  · exact .inl ⟨_,six a⟩
  by_cases o : mobile b.swap
  · exact .inr ⟨a,_,six o⟩
  have p : lowers b 3 ∨ lowers b.swap 3 := by
    by_cases mine : 25 ∈ b.1
    · by_cases theirs : 25 ∈ b.2
      · exact (g mine theirs).imp (bar_three a mine theirs) (bar_three o theirs mine)
      · exact one_bar v a mine theirs
    · by_cases theirs : 25 ∈ b.2
      · exact (one_bar (valid_swap v) o theirs mine).symm
      · exact neither v a o mine theirs (Classical.byContradiction fun s => live (.inl s))
  exact p.imp (fun h => ⟨_,h⟩) (fun h => ⟨a,_,h⟩)

theorem frozen (no : ¬mobile b) {r : Result} (m : r ∈ moves b 6 6) : r.2 = b := by
  have h := prefix_double m
  rcases r with ⟨tr,z⟩
  change Prefix b [6,6,6,6] tr z at h
  cases h with
  | nil => rfl
  | more a _ => exact (no ⟨_,a⟩).elim

theorem pos_of_lower {d : Nat} (h : lowers b d) : 2 ≤ height b := by
  obtain ⟨r,hr⟩ := moves_exist b d d
  exact Nat.le_trans (Nat.le_add_left _ _) (h.2 r hr)

theorem compact {k : Nat} (v : Valid n b) (g : good b) (cost : height b ≤ 2*k) :
    Forces (2*k) b := by
  induction k generalizing b with
  | zero =>
    apply Forces.done
    apply Classical.byContradiction
    intro play
    rcases pick v g play with ⟨_,h⟩|⟨_,_,h⟩
    · have := pos_of_lower h; omega
    · have t := pos_of_lower h; rw [symmetry] at t; omega
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    by_cases done : finished b
    · exact .done done
    have go {x : Board} (vx : Valid n x) (gx : good x) (bound : height x ≤ 2*(k+1))
        {d : Nat} (lower : lowers x d) : Forces (2*k+1) x := by
      have allow : 1 ≤ d ∧ d ≤ 6 := by
        have s := lower.1
        simp [progressDie] at s; omega
      refine .step d allow ?_
      intro r hr
      have t := lower.2 r hr
      exact ih (valid_swap (turn_valid vx hr)) (progress_result gx lower.1 hr) (by omega)
    rcases pick v g done with ⟨d,h⟩|⟨no,d,h⟩
    · exact (go v g cost h).weaken 1
    · refine .step 6 (by decide) (fun r hr => ?_)
      rw [frozen no hr]
      exact go (valid_swap v) (swap_good g) (by rwa [symmetry]) h

theorem bar_saved (s : Side) (lim : ∀ p ∈ s, p ≤ 25) (bar : 25 ∈ s) :
    sidePrice s + flag s + 35 ≤ 46*s.length := by
  have c := bound (s.erase 25) (fun p h => lim p (List.mem_of_mem_erase h))
  have l := List.length_erase_of_mem bar
  have len : 0 < s.length := List.length_pos_of_mem bar
  rw [cut bar,show price 25=10 by decide,show flag s=1 from if_pos bar]
  omega

theorem from_bar (v : Valid n b) (g : good b) (bar : 25 ∈ b.1) :
    Forces (2*(46*n-17)) b := by
  have x := bar_saved _ v.2.2.1 bar
  have y := bound _ v.2.2.2.1
  rw [v.1] at x
  rw [v.2.1] at y
  exact compact v g (by unfold height base; omega)

theorem bar_remains {z : Board} {ds : List Nat} {tr : Path}
    (p : Prefix b ds tr z) (bar : 25 ∈ b.2) : 25 ∈ z.2 := by
  induction p with
  | nil => exact bar
  | more a _ ih =>
    apply ih
    simp only [applyStep]
    split
    · exact List.mem_cons_self
    · exact bar

theorem unlock {d k : Nat} (v : Valid n b) (lane : Allows b d 25)
    (opp : 25 ∈ b.2) (hc : b.1.count 25 ≤ 4*k) :
    Forces (2*(46*n-17)+2*k) b := by
  induction k generalizing b with
  | zero =>
    have := List.count_pos_iff.mpr lane.2.2.1
    omega
  | succ k ih =>
    rw [show 2*(46*n-17)+2*(k+1)=2*(46*n-17)+2*k+1+1 by omega]
    refine .step d ⟨lane.1,lane.2.1⟩ ?_
    intro r hr
    have vz := turn_valid v hr
    have bar' := bar_remains (prefix_double hr) opp
    by_cases g : good r.2
    · exact (from_bar (valid_swap vz) (swap_good g) bar').weaken (2*k+1)
    obtain ⟨bar,_,_,no⟩ := stuck g
    obtain ⟨next,down⟩ := four_entries hr lane bar
    refine .step 3 (by decide) ?_
    intro t ht
    rw [still no t ht,Prod.swap_swap]
    exact ih vz next bar' (by omega)

theorem rapid (v : Valid n b) (h : n ≤ 15) (u : unlocked b) : Forces (92*n) b := by
  by_cases g : good b
  · rw [show 92*n=2*(46*n) by omega]
    exact compact v g (by have := height_bound v; omega)
  obtain ⟨bar,bar',no,_⟩ := stuck g
  have pos := List.length_pos_of_mem bar
  rw [v.1] at pos
  have len : b.1.count 25 ≤ b.1.length := List.count_le_length
  have len' : b.2.count 25 ≤ b.2.length := List.count_le_length
  rw [v.1] at len
  rw [v.2.1] at len'
  rw [show 92*n=2*(46*n-17)+2*4+1+25 by omega]
  apply Forces.weaken
  rcases u bar bar' with ⟨d,a⟩|⟨d,a⟩
  · exact (unlock (k:=4) v a bar' (by omega)).weaken 1
  · refine .step 3 (by decide) ?_
    intro r hr
    rw [still no r hr]
    exact unlock (k:=4) (valid_swap v) a bar (by simp only [Prod.fst_swap]; omega)

#print axioms rapid
end DoubleSix.Rules.Stride
