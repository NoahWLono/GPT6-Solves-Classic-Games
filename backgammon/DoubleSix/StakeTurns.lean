import DoubleSix.StakePlan
import DoubleSix.MonotoneScore

/-! Roll two copies at the same score and the same roller-relative board,
but reverse the names of the rollers. Any maximizing checker action is
available in the copy minimizing the same player's probability. -/
namespace DoubleSix.Stakes
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Boundary
open DoubleSix.Contest DoubleSix.Coordinate DoubleSix.Transport
open DoubleSix.Bear (rolls)

variable {k n m s r : ℕ} {x y z : ℝ}

abbrev Vect (k : ℕ) := State (Capped k) → ℝ

noncomputable def wins (k n m : ℕ) : Curve := fun j => F k (n-j) m
noncomputable def losses (k n m : ℕ) : Curve := fun j => F k n (m-j)

abbrev st (c : Capped k) := Cube.stake (decode c)

def Both (u : Vect k) (c d : Capped k) (x y z : ℝ) : Prop :=
  ∀ (b : Position) (p : Bool), x*probability.eval (u (b,p,c)) +
    y*probability.eval (u (b,!p,d)) ≤ z

variable {u : Vect k} {c d : Capped k}

theorem average (l : List Roll) (a b : Roll → ℝ) {N : ℕ} (len : l.length=N) (pos : 0<N)
    (h : ∀ i ∈ l, x*probability.eval (a i)+y*probability.eval (b i) ≤ z) :
    x*probability.eval ((l.map a).sum / N) +
      y*probability.eval ((l.map b).sum / N) ≤ z := by
  have sum (v : List Roll) (sub : ∀ i ∈ v, i ∈ l) :
      x*(v.map (fun i => probability.eval (a i))).sum +
      y*(v.map (fun i => probability.eval (b i))).sum ≤ z*v.length := by
    induction v with
    | nil => simp
    | cons j v ih =>
      have t := h j (sub j List.mem_cons_self)
      have r := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith only [t,r]
  have e := sum l (fun _ g => g)
  rw [len] at e
  rw [probability.average a l len pos,probability.average b l len pos,
    ← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (Nat.cast_pos.mpr pos)]
  exact e

theorem Range.reward (p : Range (wins k n m) (losses k n m) s r x y z)
    (hn : 1 < n) (hm : 1 < m) (sc : st c = s) (sd : st d = r) (t : Bool) (l : Side) :
    x*probability.eval ((stage k n m).win t c l) +
    y*probability.eval ((stage k n m).win (!t) d l) ≤ z := by
  change x*probability.eval (prizes k n m t
    (Cube.stake (decode c) * Cube.factor l false (decode c))) +
    y*probability.eval (prizes k n m (!t)
    (Cube.stake (decode d) * Cube.factor l false (decode d))) ≤ z
  unfold st at sc sd
  rw [award_points l c,award_points l d,sc,sd]
  have f := terminal l
  have pc := Nat.mul_pos (show 0 < s from sc ▸ stake_pos c) f.1
  have pd := Nat.mul_pos (show 0 < r from sd ▸ stake_pos d) f.1
  cases t
  · rw [Bool.not_false,gains k hn hm pc,loses k hn hm pd]
    exact (p.points _ f.1 f.2).1
  rw [Bool.not_true,loses k hn hm pc,gains k hn hm pd]
  exact (p.points _ f.1 f.2).2

theorem Range.choose (p : Range (wins k n m) (losses k n m) s r x y z)
    (hn : 1 < n) (hm : 1 < m) (sc : st c = s) (sd : st d = r)
    (tail : Both u c d x y z) (b : Position) (t : Bool) (a e : Roll)
    (same : ∀ v, v ∈ moves b.val a.1 a.2 ↔ v ∈ moves b.val e.1 e.2) :
    x*probability.eval (fold (pay _ u) (choices (stage k n m) (b,t,c) c a)) +
    y*probability.eval (fold (pay _ u) (choices (stage k n m) (b,!t,d) d e)) ≤ z := by
  let w := stage k n m
  have each (v : Plays (b,t,c) a) :
      x*probability.eval (pay _ u (Full.next w (b,t,c) c a v)) +
      y*probability.eval (pay _ u (Full.next w (b,!t,d) d e ⟨v.val,(same _).mp v.property⟩)) ≤ z := by
    by_cases g : finished v.val.2.swap
    · simp only [Full.next,g,dif_pos,pay,Sum.elim_inl,id]
      exact p.reward hn hm sc sd t _
    simp only [Full.next,dif_neg g,pay,Sum.elim_inr]
    exact tail _ (!t)
  obtain ⟨⟨i,ei⟩,l⟩ := all_actions w (b,t,c) c a (pay _ u)
  obtain ⟨⟨j,ej⟩,r⟩ := all_actions w (b,!t,d) d e (pay _ u)
  have left := l ⟨j.val,(same _).mpr j.property⟩
  have right := r ⟨i.val,(same _).mp i.property⟩
  change x*probability.eval (fold (pay _ u) (choices w (b,t,c) c a)) +
    y*probability.eval (fold (pay _ u) (choices w (b,!t,d) d e)) ≤ z
  cases t
  · change (if true then _ else _) at right
    rw [if_pos rfl] at right
    rw [ei]
    exact le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (probability.mono right) p.right) _) (each i)
  change (if true then _ else _) at left
  rw [if_pos rfl] at left
  rw [ej]
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (probability.mono left) p.left) _)
    (each ⟨j.val,(same _).mpr j.property⟩)

noncomputable def rollsNow (n m : ℕ) (u : Vect k) (b : Position) (t : Bool) (c : Capped k) :=
  probability.eval (roll (stage k n m) u b t c)

theorem Range.rolled (p : Range (wins k n m) (losses k n m) s r x y z)
    (hn : 1 < n) (hm : 1 < m) (sc : st c = s) (sd : st d = r)
    (tail : Both u c d x y z) (b : Position) (t : Bool) :
    x*rollsNow n m u b t c + y*rollsNow n m u b (!t) d ≤ z := by
  let i := fun a => fold (pay _ u) (choices (stage k n m) (b,t,c) c a)
  let j := fun a => fold (pay _ u) (choices (stage k n m) (b,!t,d) d a)
  have h := average (x:=x) (y:=y) (z:=z) rolls i j Bear.mass.1 (by decide)
    (fun a _ => p.choose hn hm sc sd tail b t a a (fun _ => Iff.rfl))
  norm_num only [Nat.cast_ofNat] at h
  exact h

#print axioms Range.rolled
end DoubleSix.Stakes
