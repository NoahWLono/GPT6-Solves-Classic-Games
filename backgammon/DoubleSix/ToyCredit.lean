import DoubleSix.ToyGame

/-! Add a credit depending linearly on stake to the score potential.
When the current stake already closes the match for A we use a
constant lower guarantee instead. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

def h (r : ℝ) (n m : ℕ) := r*m-n
def Valid (N s : ℕ) := 0 < s ∧ s ≤ 2*N

structure Game (r : ℝ) (N n m : ℕ) : Prop extends Low r where
  npos : 0 < n
  mpos : 0 < m
  ncap : n ≤ N
  mcap : m ≤ N

structure Prizes (r : ℝ) (N n m : ℕ) (P : Award) (e : ℝ) : Prop where
  floor : ∀ b j, 0 < j → j ≤ 6*N → 0 ≤ P b j + e
  goal : ∀ j, 0 < j → j ≤ 6*N → n ≤ j → 32*(N:ℝ) ≤ P false j + e
  win : ∀ j, 0 < j → j ≤ 6*N → h r n m + j ≤ P false j + e
  loss : ∀ j, 0 < j → j ≤ 6*N → h r n m - r*j ≤ P true j + e

structure Supports (r : ℝ) (N n m : ℕ) (f : Seat → ℝ) (X : Grid) (e : ℝ) : Prop where
  floor : ∀ s, Valid N s → ∀ q, 0 ≤ X s q + e
  goal : ∀ s, Valid N s → n ≤ s → ∀ q, 4*(N:ℝ) ≤ X s q + e
  line : ∀ s, Valid N s → ∀ q, h r n m + s*f q ≤ X s q + e

variable {r e : ℝ} {N n m s : ℕ} {P : Award} {f : Seat → ℝ} {X : Grid}

theorem Valid.regular (v : Valid N s) : s ≤ 6*N := by
  unfold Valid at v; omega

theorem Valid.double (v : Valid N s) (cap : s ≤ N) : Valid N (2*s) := by
  unfold Valid at *; omega

theorem Game.over (g : Game r N n m) (v : Valid N s) {a : ℝ} (le : a ≤ 1) :
    h r n m + s*a ≤ 4*N := by
  have rm := mul_le_mul_of_nonneg_right g.top (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have mv : (m:ℝ) ≤ N := Nat.cast_le.mpr g.mcap
  have sv : (s:ℝ) ≤ 2*N := by exact_mod_cast v.2
  unfold h
  linarith only [rm,mv,sv,mul_le_of_le_one_right (Nat.cast_nonneg s) le,
    Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) N]

theorem Game.last (g : Game r N n m) (v : Valid N s) (no : ¬1<m) (below : s<n) :
    h r n m + s*alpha r ≤ 0 := by
  have em : m=1 := by have := g.mpos; omega
  have gap : (s:ℝ)+1 ≤ n := by exact_mod_cast below
  have sp : 1 ≤ (s:ℝ) := by exact_mod_cast v.1
  have a := mul_nonneg (sub_nonneg.mpr sp) (sub_nonneg.mpr g.bot)
  rw [h,em,Nat.cast_one]
  unfold alpha
  linarith only [gap,a,g.bot]

theorem Supports.swap (u : Supports r N n m f X e) :
    Supports r N n m (fun q => f q.flip) (Toy.swap X) e :=
  ⟨fun s v q => u.floor s v q.flip,fun s v ns q => u.goal s v ns q.flip,
    fun s v q => u.line s v q.flip⟩

theorem min_credit {a b c : ℝ} (l : a ≤ b+e) (d : a ≤ c+e) :
    a ≤ min b c + e := by
  rw [← min_add_add_right]
  exact le_min l d

theorem Supports.response (u : Supports r N n m f X e) (free : Bool)
    (g : Game r N n m) (ok : ∀ q, q.canB → f q ≤ 2*f ba) :
    Supports r N n m f (respond m free X) e := by
  constructor
  · intro s v q
    rw [respond]
    split
    · rename_i yes
      exact min_credit (u.floor s v q)
        (u.floor _ (v.double (yes.2.2.le.trans g.mcap)) ba)
    exact u.floor s v q
  · intro s v ns q
    rw [respond]
    split
    · rename_i yes
      exact min_credit (u.goal s v ns q)
        (u.goal _ (v.double (yes.2.2.le.trans g.mcap)) (by omega) ba)
    exact u.goal s v ns q
  intro s v q
  rw [respond]
  split
  · rename_i yes
    refine min_credit (u.line s v q) ?_
    have visit := u.line _ (v.double (yes.2.2.le.trans g.mcap)) ba
    push_cast at visit
    linarith only [visit,mul_le_mul_of_nonneg_left (ok q yes.1) (Nat.cast_nonneg s)]
  exact u.line s v q

#print axioms Supports.response
end
end DoubleSix.Toy
