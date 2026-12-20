import DoubleSix.TiltLimits
import DoubleSix.TiltPhase

/-! Replace all personal-limit tests by one finite collection of
normalized inequalities. No uniqueness premise. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Personal (Levels ArenaNode e owner stake project pull)
open Filter Topology Function

variable {r : ℝ} {h : ℕ} {x : Vector}

def firstState (h : ℕ) (d : Roll) : ArenaNode h := (initial,decide (d.1<d.2),none)

noncomputable def price (h : ℕ) (r : ℝ) (u : ArenaNode h → ℝ) :=
  (Cube.opening.map fun d =>
    fold (pay _ u) (choices (gameAt r h) (firstState h d) none d)).sum / 30

theorem first_mono (r : ℝ) {u v : ArenaNode h → ℝ}
    (le : ∀ b p, u (b,p,none) ≤ v (b,p,none)) :
    price h r u ≤ price h r v := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Bear.sum_mono
  intro d _
  let s := firstState h d
  let t := next (gameAt r h) s none d
  have each (q : Plays s d) : pay _ u (t q) ≤ 1 * pay _ v (t q) := by
    rw [one_mul]
    by_cases hit : finished q.val.2.swap
    · simp only [t,pay,next,dif_pos hit,Sum.elim_inl,le_refl]
    simp only [t,pay,next,dif_neg hit,Sum.elim_inr]
    exact le _ _
  have g := Transport.tree_le s.2.1 (pay _ u) (pay _ v) t t zero_le_one each
    (base s d) (moves s.1.val d.1 d.2).attach
  rw [one_mul] at g
  exact g

theorem first_price (h : ℕ) (r : ℝ) (x : Vector) :
    price h r (pull true x) = opening r x := by
  have each (d : Roll) :
      fold (pay _ (pull true x)) (choices (gameAt r h) (firstState h d) none d) =
        action r x (toss d) d := by
    have eq : project true (firstState h d) = toss d := by
      simp [project,firstState,toss,owner,e,decode,Cube.center]
    have a := stake_action r x (firstState h d) d
    have b : stake (firstState h d).2.2 = 1 := by
      simp [stake,firstState,decode,Cube.center,Cube.stake]
    rw [eq,b,one_mul] at a
    exact a
  simp only [price,opening,each]

theorem below_W (h : ℕ) (bound : x ≤ update r x) : opening r x ≤ W h r := by
  rw [← first_price h]
  exact first_mono r (u:=pull true x) (v:=solved h r)
    (fun b p => fixed_lower bound h (b,p,none))

theorem above_W (lo : 1 ≤ r) (hi : r ≤ 2) (h : ℕ) :
    W h r ≤ opening r ((update r)^[h] high) := by
  rw [← first_price h]
  apply first_mono r (u:=solved h r)
  intro b p
  let s : ArenaNode h := (b,p,none)
  have a := (show Monotone (run h r) from mono _ _).iterate h (upper_start lo hi h)
  have eq : (run h r)^[h] (solved h r) = solved h r :=
    IsFixedPt.iterate (equation _ _) h
  rw [eq] at a
  have z := a s
  rw [untouched r high h s (show 0+h ≤ h by omega)] at z
  exact z

theorem squeeze_W {b : Vector} (lo : 1 ≤ r) (hi : r ≤ 2)
    (fixed : update r b=b)
    (conv : Tendsto (fun n => (update r)^[n] high) atTop (𝓝 b)) :
    Tendsto (fun h => W h r) atTop (𝓝 (opening r b)) := by
  have a := (continuous_opening r).continuousAt.tendsto.comp conv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun h => below_W h fixed.ge) (above_W lo hi)

theorem finite_test (lo : 1 ≤ r) (hi : r ≤ 2) :
    passes r ↔ ∃ b : Vector, boxed b ∧ update r b=b ∧ 0 ≤ opening r b := by
  constructor
  · intro pass
    obtain ⟨b,bd,e,t⟩ := extremes lo hi
    exact ⟨b,bd,e,ge_of_tendsto (squeeze_W lo hi e t)
      (Eventually.of_forall pass.2.2)⟩
  rintro ⟨b,_,eq,pay⟩
  exact ⟨lo,hi,fun h => pay.trans (below_W h eq.ge)⟩

theorem witness (lo : 1 ≤ r) (hi : r ≤ 2) :
    r ≤ critical ↔ ∃ x : Vector, x ≤ update r x ∧ 0 ≤ opening r x := by
  rw [← pass_iff lo]
  constructor
  · intro test
    obtain ⟨b,_,fixed,value⟩ := (finite_test lo hi).mp test
    exact ⟨b,fixed.ge,value⟩
  rintro ⟨b,stable,value⟩
  exact ⟨lo,hi,fun h => value.trans (below_W h stable)⟩

#print axioms squeeze_W
#print axioms finite_test
#print axioms witness
end DoubleSix.Tilt
