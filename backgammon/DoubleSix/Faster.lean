import DoubleSix.Exhaust

/-! Uniform termination using the grouped accounting for double threes. -/
namespace DoubleSix.Rules.Burden
open DoubleSix.Rules.Stride (mobile blocked move3 no_blots paired frozen flag prefix_double bar_remains)
variable {b : Board} {n : Nat}

theorem one_bar (v : Valid n b) (a : ¬mobile b) (o : ¬mobile b.swap)
    (own : 25 ∈ b.1) (free : 25 ∉ b.2) : lowers b 3 ∨ lowers b.swap 3 := by
  by_cases other : 3 ∈ b.2
  · have cnt : 2 ≤ b.2.count 6 := blocked a own (by decide) (by decide) (fun _ => rfl)
    have sixes : 6 ∈ b.2 := List.count_pos_iff.mp (by omega)
    exact .inr (before_bar o free own sixes other (valid_swap v))
  · exact .inl (entry v o (move3 own (by decide) (by decide) (fun _ => rfl) other)
      (.inr (List.count_eq_zero.mpr other)))

theorem neither (v : Valid n b) (a : ¬mobile b) (o : ¬mobile b.swap)
    (free : 25 ∉ b.1) (clear : 25 ∉ b.2) (live : active b.1) :
    lowers b 3 ∨ lowers b.swap 3 := by
  obtain ⟨p,hp,pos,far⟩ := farthest live
  have up := v.2.2.1 p hp
  have hi : p ≤ 24 := by have ne : p ≠ 25 := fun e => free (e ▸ hp); omega
  have lo : 6 < p := by
    apply Nat.lt_of_not_le
    intro small
    apply a
    refine ⟨p,by decide,by decide,hp,pos,up,fun h => (free h).elim,?_⟩
    rw [if_neg (Nat.not_lt.mpr small)]
    exact ⟨fun i h => Nat.le_trans (far _ h) small,.inr far⟩
  obtain ⟨first,second⟩ := paired a o free clear hp lo hi
  by_cases bad : 25-(p-3) ∈ b.2
  · have q : 31-p ∈ b.2 := List.count_pos_iff.mp (by omega)
    have empty : 25-(31-p-3) ∉ b.1 := by
      have h := (valid_swap v).2.2.2.2 _ bad (by omega) (by omega)
      rw [show 31-p-3=25-(p-3) by omega]; exact h
    exact .inr (stack (b:=b.swap)
      (move3 q (by omega) (by omega) (fun h => (clear h).elim) empty)
      second (by omega) clear (no_blots a o free clear))
  · exact .inl (stack (move3 hp (by omega) up (fun h => (free h).elim) bad)
      first (by omega) free (no_blots o a clear free))

theorem bar_three (v : Valid n b) (o : ¬mobile b.swap) (no : ¬mobile b) (bar : 25 ∈ b.1) (other : 25 ∈ b.2)
    (h : ready b) : lowers b 3 := by
  obtain ⟨d,hd,p,a⟩ := h
  have eq := a.2.2.2.2.2.1 bar
  subst p
  simp [progressDie] at hd
  rcases hd with rfl|rfl
  · exact entry v o a (.inl other)
  · exact False.elim (no ⟨_,a⟩)

theorem pick (v : Valid n b) (g : good b) (live : ¬finished b) :
    (∃ d, lowers b d) ∨ (¬mobile b ∧ ∃ d, lowers b.swap d) := by
  by_cases a : mobile b
  · exact .inl ⟨_,six_turn a⟩
  by_cases o : mobile b.swap
  · exact .inr ⟨a,_,six_turn o⟩
  have p : lowers b 3 ∨ lowers b.swap 3 := by
    by_cases mine : 25 ∈ b.1
    · by_cases theirs : 25 ∈ b.2
      · exact (g mine theirs).imp (bar_three v o a mine theirs) (bar_three (valid_swap v) a o theirs mine)
      · exact one_bar v a o mine theirs
    · by_cases theirs : 25 ∈ b.2
      · exact (one_bar (valid_swap v) o a theirs mine).symm
      · exact neither v a o mine theirs (Classical.byContradiction fun s => live (.inl s))
  exact p.imp (fun h => ⟨_,h⟩) (fun h => ⟨a,_,h⟩)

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
    sideCost s + flag s + 31 ≤ 42*s.length := by
  have c := bound (s.erase 25) (fun p h => lim p (List.mem_of_mem_erase h))
  have l := List.length_erase_of_mem bar
  have len : 0 < s.length := List.length_pos_of_mem bar
  rw [cut bar,show price 25=10 by decide,show flag s=1 from if_pos bar]
  omega

theorem from_bar (v : Valid n b) (g : good b) (bar : 25 ∈ b.1) :
    Forces (2*(42*n-15)) b := by
  have x := bar_saved _ v.2.2.1 bar
  have y := bound _ v.2.2.2.1
  rw [v.1] at x
  rw [v.2.1] at y
  exact compact v g (by unfold height base; omega)

theorem unlock {d k : Nat} (v : Valid n b) (lane : Allows b d 25)
    (opp : 25 ∈ b.2) (hc : b.1.count 25 ≤ 4*k) :
    Forces (2*(42*n-15)+2*k) b := by
  induction k generalizing b with
  | zero =>
    have := List.count_pos_iff.mpr lane.2.2.1
    omega
  | succ k ih =>
    rw [show 2*(42*n-15)+2*(k+1)=2*(42*n-15)+2*k+1+1 by omega]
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

theorem rapid (v : Valid n b) (h : n ≤ 15) (u : unlocked b) : Forces (84*n) b := by
  by_cases g : good b
  · rw [show 84*n=2*(42*n) by omega]
    exact compact v g (by have := height_bound v; omega)
  obtain ⟨bar,bar',no,_⟩ := stuck g
  have pos := List.length_pos_of_mem bar
  rw [v.1] at pos
  have len : b.1.count 25 ≤ b.1.length := List.count_le_length
  have len' : b.2.count 25 ≤ b.2.length := List.count_le_length
  rw [v.1] at len
  rw [v.2.1] at len'
  rw [show 84*n=2*(42*n-15)+2*4+1+21 by omega]
  apply Forces.weaken
  rcases u bar bar' with ⟨d,a⟩|⟨d,a⟩
  · exact (unlock (k:=4) v a bar' (by omega)).weaken 1
  · refine .step 3 (by decide) ?_
    intro r hr
    rw [still no r hr]
    exact unlock (k:=4) (valid_swap v) a bar (by simp only [Prod.fst_swap]; omega)

#print axioms rapid
end DoubleSix.Rules.Burden
