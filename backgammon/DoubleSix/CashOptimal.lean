import DoubleSix.CashDrift

/-! Attainment and optimality of the greatest guarantee against all
opponents. No uniqueness or prior stake-contraction certificate. -/
namespace DoubleSix.Cash
open Set
noncomputable section
variable {S C : Type} {G : Game S} {i : Bool} {a : S → ℝ}

-- An adversary optimizing the conditional price. This adversary is
-- used only against a strategy already known to be safe.
def oppose (i : Bool) (a : S → ℝ) : Actor S Unit where
  pick _ t := match t with
    | .fork _ l r => if bell i a l ≤ bell i a r then Prob.left else Prob.right
    | _ => Prob.left
  update _ _ _ := ()

theorem challenge (i : Bool) (a : S → ℝ) (σ : Actor S C) (t : Tree S) (c : C) :
    one i σ (oppose i a) 2 (signed i) (flat a) t c () ≤ bell i a t := by
  induction t generalizing c with
  | pay _ | next _ => exact le_rfl
  | fork p l r x y =>
    simp only [one,decideAt,oppose,bell]
    by_cases h : p=i
    · simp only [if_pos h]
      exact Prob.upper _ (le_max_of_le_left (x _)) (le_max_of_le_right (y _))
    simp only [if_neg h]
    split
    next le => rw [Prob.use_left,min_eq_left le]; exact x _
    next le => rw [Prob.use_right,min_eq_right (le_of_not_ge le)];exact y _
  | toss w l r x y =>
    simp only [one,oppose,bell]
    exact w.mono (x _) (y _)
  | raise t x =>
    simp only [one,oppose,bell]
    exact mul_le_mul_of_nonneg_left (x _) (by norm_num)

theorem fixed_ceiling (ok : Rules G) (fix : step G i a=a) (lo : ∀ s, -3 ≤ a s)
    {σ : Actor S C} {s : S} {c : C} (safe : Safe G i σ s c) :
    expected G i σ (oppose i a) s c () ≤ a s := by
  have loss : run G i σ (oppose i a) 2 (signed i) (flat a) 1 ≤ flat a := by
    intro z b e
    exact (challenge i a σ (G z) b).trans (congrFun fix z).le
  have low : (-3:ℝ) • (1 : Price S C Unit) ≤ flat a := by
    intro z b e
    change (-3:ℝ)*1 ≤ a z
    rw [mul_one]
    exact lo _
  exact (safe (oppose i a) ()).ceiling ok loss (-3) low

def guarantees (G : Game S) (i : Bool) (s : S) : Set ℝ :=
  {r | ∃ (C : Type) (σ : Actor S C) (c : C), Security G i σ s c r}

theorem best [Finite S] (ok : Rules G)
    (least : IsLeast {x | step G i x=x} a) (box : ∀ s, |a s| ≤ 3) :
    ∃ w : Witness G i a, ∀ s, Security G i w.actor s none (a s) ∧
      IsGreatest (guarantees G i s) (a s) := by
  have lo (s : S) := (abs_le.mp (box s)).1
  have hi (s : S) := (abs_le.mp (box s)).2
  obtain ⟨w⟩ := obtain_witness ok least (fun s => by linarith only [lo s])
  refine ⟨w,fun s => ⟨w.guarantee ok hi s,⟨Mode,w.actor,none,w.guarantee ok hi s⟩,?_⟩⟩
  rintro r ⟨C,σ,c,safe,earn⟩
  exact (earn (oppose i a) ()).trans (fixed_ceiling ok w.fixed lo safe)

#print axioms best
end
end DoubleSix.Cash
