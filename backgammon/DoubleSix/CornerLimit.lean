import DoubleSix.CornerParity

/-! These finite-cap fixed points are actual saddle prices. The
sequence has no limit as the cap is removed. -/
namespace DoubleSix.Reduced.Corner.Cap
open DoubleSix.Cash Filter Topology
open Place
noncomputable section

theorem entry_safe {X : Type} (i : Bool) (σ : Actor State X) (t : Cash.Tree State) (c : X) :
    Entry.Safe game i σ t c := by
  intro Y τ d
  have pos : 0 ≤ (flat bound : Price State X Y) := fun s _ _ => by
    change 0 ≤ bound s
    unfold bound
    positivity
  have cost : run game i σ τ 2 abs (flat bound) 1 ≤ flat bound := fun s u v =>
    (one_worst i σ τ (by norm_num) abs bound le_rfl (game s) u v).trans (escrow s)
  refine ⟨one i σ τ 2 abs (flat bound) t c d,?_⟩
  intro n
  exact one_mono _ _ _ (by norm_num) le_rfl
    ((run_mono _ _ _ _ (by norm_num) le_rfl pos n).trans
      (run_upper _ _ _ _ (by norm_num) cost n)) t c d

theorem certify (i : Bool) (x : State → ℝ) (fx : step game i x = x)
    (low : ∀ s, -3 ≤ x s) (t : Cash.Tree State) :
    Entry.Security game (!i) (oppose i x) t () (-bell i x t) := by
  refine ⟨entry_safe _ _ _ _,?_⟩
  intro Y τ d
  have h : Entry.Safe game i τ t d := entry_safe i τ t d
  rw [(h (oppose i x) ()).opposite]
  exact neg_le_neg (Entry.fixed_ceiling rules fx low h)

def left := oppose true (-value)
def right := oppose false value

theorem policies (t : Cash.Tree State) :
    Entry.Security game false left t () (bell false value t) ∧
    Entry.Security game true right t () (-bell false value t) := by
  have alt : step game true (-value) = -value := by
    funext s
    exact (exchange false value (game s)).trans (congrArg Neg.neg (congrFun exact_price s))
  have h := certify true (-value) alt
    (fun s => neg_le_neg (abs_le.mp (bounded s)).2) t
  change Entry.Security game false left t () (-bell (!false) (-value) t) at h
  rw [exchange,neg_neg] at h
  exact ⟨h,certify false value exact_price (fun s => (abs_le.mp (bounded s)).1) t⟩

theorem solved (s : State) :
    Entry.saddle game (game s) ∧ Entry.expected game false left right (game s) () () = value s := by
  obtain ⟨h,k⟩ := policies (game s)
  exact ⟨⟨_,Unit,Unit,left,right,(),(),h,k⟩,(Entry.price h k).trans (congrFun exact_price s)⟩

def income (k : ℕ) := Entry.expected game false left right (game (root,k)) () ()

theorem alternating (n : ℕ) : income (2*n) = 1/7 ∧ income (2*n+1) = 2/7 := by
  have e : (2*n)%2=0 := by omega
  have o : (2*n+1)%2≠0 := by omega
  unfold income
  rw [(solved _).2,(solved _).2]
  simp [value,layer,root,signed,pay,e,o]

theorem divergent (r : ℝ) : ¬ Tendsto income atTop (𝓝 r) := by
  intro h
  obtain ⟨n,u⟩ := (Metric.tendsto_atTop.mp h) (1/14) (by norm_num)
  have a := u (2*n) (by omega)
  have b := u (2*n+1) (by omega)
  rw [(alternating n).1,Real.dist_eq] at a
  rw [(alternating n).2,Real.dist_eq] at b
  linarith [(abs_lt.mp a).1,(abs_lt.mp b).2]

#print axioms policies
#print axioms solved
#print axioms alternating
#print axioms divergent
end
end DoubleSix.Reduced.Corner.Cap
