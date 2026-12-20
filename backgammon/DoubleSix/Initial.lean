import DoubleSix.Executable
import DoubleSix.Match

namespace DoubleSix.Executable
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Bear (rolls mass sum_mono)
open Function

variable {C : Type} (rewards : Rewards C)

def Bounded (l u : ℚ) : Prop :=
  (∀ t c, l ≤ rewards.pass t c ∧ rewards.pass t c ≤ u) ∧
  (∀ t c loser, l ≤ rewards.win t c loser ∧ rewards.win t c loser ≤ u)

theorem roll_bound {l u : ℚ} (b : Bounded rewards l u) (s : State C) (c : C)
    (x : ℚ) (hx : l ≤ x ∧ x ≤ u) :
    l ≤ roll rewards (fun _ => x) s c ∧ roll rewards (fun _ => x) s c ≤ u := by
  let f (r : Roll) := after rewards (fun _ => x) s c (checker rewards (fun _ => x) s c r)
  have bounds (r : Roll) : l ≤ f r ∧ f r ≤ u := by
    unfold f after
    split
    · exact b.2 _ _ _
    · exact hx
  have const (z : ℚ) : (rolls.map fun _ => z).sum = 36 * z := by
    have same (a : List Roll) : (a.map fun _ => z).sum = a.length * z := by
      induction a with
      | nil => simp
      | cons i a ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; push_cast; ring
    rw [same,mass.1]; norm_num
  have below : (rolls.map fun _ => l).sum ≤ (rolls.map f).sum :=
    List.sum_le_sum (fun i _ => (bounds i).1)
  have above : (rolls.map f).sum ≤ (rolls.map fun _ => u).sum :=
    List.sum_le_sum (fun i _ => (bounds i).2)
  rw [const] at below above
  change l ≤ (rolls.map f).sum / 36 ∧ (rolls.map f).sum / 36 ≤ u
  constructor <;> linarith

theorem step_bound {l u : ℚ} (b : Bounded rewards l u) (s : State C) (x : ℚ)
    (hx : l ≤ x ∧ x ≤ u) :
    l ≤ step rewards (fun _ => x) s ∧ step rewards (fun _ => x) s ≤ u := by
  have e := roll_bound rewards b s s.2.2 x hx
  have p := b.1 s.2.1 s.2.2
  have t := roll_bound rewards b s (rewards.accepted s.2.1 s.2.2) x hx
  unfold step
  dsimp only
  split
  · split
    · exact ⟨le_min e.1 (le_max_of_le_left p.1),min_le_of_left_le e.2⟩
    · exact ⟨le_max_of_le_left e.1,max_le e.2 (min_le_of_left_le p.2)⟩
  · exact e

theorem initial_pair {l u : ℚ} (b : Bounded rewards l u) (h : l ≤ u) :
    (fun _ => (l:ℝ)) ≤ T _ (game (terms rewards)) (fun _ => (l:ℝ)) ∧
    T _ (game (terms rewards)) (fun _ => (u:ℝ)) ≤ (fun _ => (u:ℝ)) := by
  let L : Vector C := fun _ => l
  let U : Vector C := fun _ => u
  change embed L ≤ T _ _ (embed L) ∧ T _ _ (embed U) ≤ embed U
  rw [← exact_step,← exact_step]
  constructor
  · intro s
    exact Rat.cast_le.mpr (step_bound rewards b s l ⟨le_rfl,h⟩).1
  · intro s
    exact Rat.cast_le.mpr (step_bound rewards b s u ⟨h,le_rfl⟩).2

variable [Fintype C]

theorem executable_certificate {l u : ℚ} (b : Bounded rewards l u) (h : l ≤ u)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ n, Bracket _ (game (terms rewards))
      (embed (evaluate rewards n l)) (embed (evaluate rewards n u)) ε := by
  obtain ⟨lo,hi⟩ := initial_pair rewards b h
  obtain ⟨n,hn⟩ := finite_certificate _ _ lo hi pos
  exact ⟨n,by rw [exact_iterate,exact_iterate]; exact hn⟩

def cash (k : ℕ) (jacoby : Bool) : Rewards (Capped k) where
  canOffer := eligible
  accepted := accept
  pass t c := if t then -(Cube.stake (decode c) : ℚ) else Cube.stake (decode c)
  win t c loser :=
    let points := Cube.stake (decode c) * Cube.factor loser jacoby (decode c)
    if t then -(points:ℚ) else points

theorem cash_terms (k : ℕ) (j : Bool) : terms (cash k j) = money k j := by
  simp [terms,cash,money,layer,apply_ite]

theorem cash_bound (k : ℕ) (j : Bool) :
    Bounded (cash k j) (-(3 * 2^k)) (3 * 2^k) := by
  have stake (c : Capped k) : Cube.stake (decode c) ≤ 2^k := by
    unfold Cube.stake
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    cases c with
    | none => exact Nat.zero_le _
    | some a => exact a.1.isLt
  have points (c : Capped k) (l : Side) :
      Cube.stake (decode c) * Cube.factor l j (decode c) ≤ 3 * 2^k := by
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul _ (stake c)
    unfold Cube.factor
    split
    · decide
    · split <;> decide
  constructor
  · intro t c
    have le : (Cube.stake (decode c) : ℚ) ≤ 2^k := by exact_mod_cast stake c
    have z : (0:ℚ) ≤ Cube.stake (decode c) := by positivity
    cases t <;> simp only [cash,if_true,Bool.false_eq_true,if_false] <;> constructor <;> linarith
  · intro t c l
    have le : (↑(Cube.stake (decode c) * Cube.factor l j (decode c)) : ℚ) ≤ 3 * 2^k := by
      exact_mod_cast points c l
    have z : (0:ℚ) ≤ ↑(Cube.stake (decode c) * Cube.factor l j (decode c)) := by positivity
    cases t <;> simp only [cash,if_true,Bool.false_eq_true,if_false] <;> constructor <;> linarith

theorem money_certificate (k : ℕ) (j : Bool) {ε : ℝ} (pos : 0 < ε) :
    ∃ n, Bracket _ (game (money k j))
      (embed (evaluate (cash k j) n (-(3 * 2^k))))
      (embed (evaluate (cash k j) n (3 * 2^k))) ε := by
  rw [← cash_terms]
  have h : (0:ℚ) ≤ 3 * 2^k := by positivity
  exact executable_certificate _ (cash_bound k j) (by linarith) pos

#print axioms money_certificate
end DoubleSix.Executable
