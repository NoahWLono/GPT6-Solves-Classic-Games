import DoubleSix.ToyRange

/-! The opening surplus pays for a finite lottery horizon in each
game, simultaneously at every score up to N. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split
noncomputable section

variable {r : ℝ} {N n m k : ℕ}

theorem Game.ceiling (g : Game r N n m) {j : ℕ} (hi : j ≤ 6*N) :
    h r n m + j ≤ 32*N := by
  have a := mul_le_mul_of_nonneg_right g.top (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have b : (m:ℝ) ≤ N := Nat.cast_le.mpr g.mcap
  have c : (j:ℝ) ≤ 6*N := by exact_mod_cast hi
  unfold h
  linarith only [a,b,c,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) n]

theorem Game.wins (_g : Game r N n m) (k : ℕ) (spent : Bool) (j : ℕ) (jp : 0 < j)
    (done : n ≤ j) : next r N k n m spent false j = 32*N := by
  rw [next,if_pos jp,if_neg Bool.false_ne_true,Nat.sub_eq_zero_of_le done,play,dif_pos rfl]

theorem Game.continuations (g : Game r N n m) (k : ℕ) (spent : Bool)
    (lower : ∀ i j, Game r N i j → i+j < n+m → ∀ f, h r i j ≤ play r N k i j f) :
    Prizes r N n m (next r N k n m spent) 0 := by
  constructor
  · intro b j jp _
    rw [add_zero,next,if_pos jp]
    split <;> exact (range g.toLow _ _ _ _ _).1
  · intro j jp _ done
    rw [add_zero,g.wins k spent j jp done]
  · intro j jp hi
    rw [add_zero]
    rcases le_or_gt n j with past|short
    · rw [g.wins k spent j jp past]
      exact g.ceiling hi
    rw [next,if_pos jp,if_neg Bool.false_ne_true]
    have good : Game r N (n-j) m :=
      ⟨g.toLow,by omega,g.mpos,(Nat.sub_le _ _).trans g.ncap,g.mcap⟩
    refine le_trans ?_ (lower _ _ good (by omega) _)
    rw [h,h,Nat.cast_sub short.le]
    linarith
  intro j jp _
  rw [add_zero,next,if_pos jp,if_pos rfl]
  rcases le_or_gt m j with past|short
  · refine le_trans ?_ (range g.toLow _ _ _ _ _).1
    unfold h
    have le := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr past : (m:ℝ) ≤ j)
      (zero_le_one.trans g.bot)
    linarith only [le,Nat.cast_nonneg (α:=ℝ) n]
  have good : Game r N n (m-j) :=
    ⟨g.toLow,g.npos,by omega,g.ncap,(Nat.sub_le _ _).trans g.mcap⟩
  refine le_trans ?_ (lower _ _ good (by omega) _)
  rw [h,h,Nat.cast_sub short.le]
  exact le_of_eq (by ring)

theorem surplus (h : Low r) : 1/10 ≤ (alpha r-beta r)/2 := by
  unfold alpha beta
  linarith only [h.top]

theorem floor {n m : ℕ} (g : Game r N n m) (time : cut N (k+1) ≤ 1/10) (spent : Bool) :
    h r n m ≤ play r N k n m spent := by
  have good := g.continuations k spent
    (fun i j sg less f => floor sg time f)
  have atStart := (initial g le_rfl good (!crawford n m spent) k).2
  rw [play_eq g.npos g.mpos]
  linarith only [atStart,time,surplus g.toLow]
termination_by n+m
decreasing_by omega

theorem positive_credit (g : Game r N n m) (time : cut N (k+1) ≤ 1/20) (spent : Bool) :
    h r n m + 1/20 ≤ play r N k n m spent := by
  have good := g.continuations k spent (fun _ _ sg _ f =>
    floor (k:=k) sg (time.trans (by norm_num)) f)
  have atStart := (initial g le_rfl good (!crawford n m spent) k).2
  rw [play_eq g.npos g.mpos]
  linarith only [atStart,time,surplus g.toLow]

#print axioms floor
#print axioms positive_credit
end
end DoubleSix.Toy
