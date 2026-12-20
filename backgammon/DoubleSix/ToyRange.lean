import DoubleSix.ToyTimeout

/-! All finite game prices are scaled probabilities in [0,32N].
These bounds are independent of the horizon. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

def Range (N : ℕ) (a : ℝ) := 0 ≤ a ∧ a ≤ 32*N
def Bounded (N : ℕ) (X : Grid) := ∀ s, 0 < s → ∀ q, Range N (X s q)
def Pays (N : ℕ) (P : Award) := ∀ b s, 0 < s → Range N (P b s)

variable {r a b t : ℝ} {N n m : ℕ} {P : Award} {X : Grid}

theorem Range.zero (N : ℕ) : Range N 0 :=
  ⟨le_rfl,mul_nonneg (by norm_num) (Nat.cast_nonneg _)⟩

theorem Range.min (l : Range N a) (d : Range N b) : Range N (min a b) :=
  ⟨le_min l.1 d.1,(min_le_left _ _).trans l.2⟩

theorem Range.mix (l : Range N a) (d : Range N b) (lo : 1/8 ≤ t) (hi : t ≤ 1) :
    Range N (Toy.mix t a b) := by
  have z : 0 ≤ t := by linarith only [lo]
  have v := sub_nonneg.mpr hi
  refine ⟨add_nonneg (mul_nonneg z l.1) (mul_nonneg v d.1),?_⟩
  unfold Toy.mix
  linarith only [mul_le_mul_of_nonneg_left l.2 z,mul_le_mul_of_nonneg_left d.2 v]

theorem Bounded.respond (u : Bounded N X) (m : ℕ) (free : Bool) :
    Bounded N (Toy.respond m free X) := by
  intro s hs q
  rw [Toy.respond]
  split
  · exact (u _ hs _).min (u _ (by omega) _)
  exact u _ hs _

theorem Bounded.delay (u : Bounded N X) (m : ℕ) (free : Bool) :
    Bounded N (Toy.delay m free X) :=
  Bounded.respond (X:=swap X) (fun s hs q => u s hs q.flip) m free

theorem Bounded.visit (u : Bounded N X) (n m : ℕ) (free : Bool) (d : Odds r)
    (pay : Pays N P) : Bounded N (Toy.visit r n m free P X) := by
  have t : Bounded N (choose r n P X) := by
    intro s hs q
    have simple b := (pay b s hs).mix (pay (!b) s hs) d.simple d.p_le
    have risk b := (pay b (3*s) (by omega)).mix (u s hs q.flip) d.triple d.stop
    rw [choose]
    split
    · exact (simple true).min (risk false)
    split
    · exact risk true
    exact simple false
  have price := t.respond m free
  intro s hs q
  rw [Toy.visit,send]
  split
  · exact (pay false s hs).min (price _ (by omega) bb)
  exact price.delay m free _ hs _

theorem Pays.opening (pay : Pays N P) (n m : ℕ) (free : Bool) (d : Odds r) (k : ℕ) :
    Range N (Toy.opening r n m free P k) := by
  have bound : Bounded N (rounds r n m free P k) := by
    induction k with
    | zero => exact fun _ _ _ => Range.zero N
    | succ k ih => exact (ih.visit n m free d pay).delay m free
  have v := bound.visit n m free d pay 1 (by decide)
  have a := v ac
  have b := v bc
  rw [Toy.opening]
  unfold Range at *
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

def next (r : ℝ) (N k n m : ℕ) (spent : Bool) : Award := fun b j =>
  if 0<j then
    if b then play r N k n (m-j) (spent || crawford n m spent)
    else play r N k (n-j) m (spent || crawford n m spent)
  else 0

theorem play_eq {n m : ℕ} (n0 : 0 < n) (m0 : 0 < m) (r : ℝ) (N k : ℕ) (spent : Bool) :
    play r N k n m spent =
    opening r n m (!crawford n m spent) (next r N k n m spent) k := by
  rw [play,dif_neg n0.ne',dif_neg m0.ne']
  unfold next
  simp only [dite_eq_ite]

theorem range (g : Low r) (N k n m : ℕ) (spent : Bool) : Range N (play r N k n m spent) := by
  rcases Nat.eq_zero_or_pos n with rfl|np
  · rw [play,dif_pos rfl]
    exact ⟨(Range.zero _).2,le_rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · rw [play,dif_neg np.ne',dif_pos rfl]
    exact Range.zero N
  rw [play_eq np mp]
  apply Pays.opening _ _ _ _ (odds g)
  intro b j jp
  rw [next,if_pos jp]
  split
  · exact range g N k n (m-j) _
  exact range g N k (n-j) m _
termination_by n+m
decreasing_by all_goals omega

#print axioms range
end
end DoubleSix.Toy
