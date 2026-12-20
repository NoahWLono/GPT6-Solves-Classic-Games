import DoubleSix.ExpRound

/-! Stability under changes of the two exponential payoff bases.
At fixed permissions there are only finitely many different point prizes. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary Filter Topology

variable {h : ℕ} {A L B M δ : ℝ}

theorem near (nonneg : 0 ≤ δ) (pay : ∀ p i, 0 < i → i ≤ depth h →
    prize A L p i ≤ prize B M p i + δ) : J h A L ≤ J h B M + δ := by
  let offset : Units := ⟨1,δ,zero_le_one⟩
  have rel := more (A:=A) (B:=B) (L:=L) (M:=M) (le_refl h)
  unfold book menu at rel
  have cmp := rel.opening (u:=unit) (v:=offset) (i:=0) (j:=0)
    (by simpa [offset,unit,Units.eval] using nonneg)
    (fun p i hi hi' => by simpa [offset,unit,Units.eval] using pay p i hi hi')
  change unit.eval (J h A L) ≤ offset.eval (J h B M) at cmp
  simpa [offset,unit,Units.eval] using cmp

theorem continuous_J (h : ℕ) : Continuous (fun z : ℝ × ℝ => J h z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have close : ∀ᶠ w in 𝓝 x, ∀ p : Bool, ∀ i : Fin (depth h + 1),
      |prize w.1 w.2 p i - prize x.1 x.2 p i| < ε/2 := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun i => ?_
    have ct : Continuous (fun w : ℝ × ℝ => prize w.1 w.2 p i) := by
      cases p
      · exact continuous_fst.pow _
      exact continuous_snd.pow _
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ct.continuousAt (x:=x))
      (ε/2) (half_pos pos)
  filter_upwards [close] with w cl
  have upper : J h w.1 w.2 ≤ J h x.1 x.2 + ε/2 := by
    refine near (half_pos pos).le fun p i _ hi => ?_
    have e : prize w.1 w.2 p i - prize x.1 x.2 p i < ε/2 :=
      (abs_lt.mp (cl p ⟨i,Nat.lt_succ_of_le hi⟩)).2
    linarith only [e]
  have lower : J h x.1 x.2 ≤ J h w.1 w.2 + ε/2 := by
    refine near (half_pos pos).le fun p i _ hi => ?_
    have e : -(ε/2) < prize w.1 w.2 p i - prize x.1 x.2 p i :=
      (abs_lt.mp (cl p ⟨i,Nat.lt_succ_of_le hi⟩)).1
    linarith only [e]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [lower,upper,pos]

#print axioms continuous_J
end DoubleSix.Exponential
