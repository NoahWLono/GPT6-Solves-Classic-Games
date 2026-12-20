import DoubleSix.LoneSchedule

/-! Exact joint distribution of the winner and the high-award
event when both players use the prescription. The four basis
schedules below are indicator claims under fixed play, whether
or not the rule is optimal for a claim in isolation. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls)

variable {x y : Nat}

def highProbability (x y : Nat) : ℝ := (code LoneHigh.table x y : ℝ) / LoneHigh.table.scale
def signedWin (x y : Nat) := raw LoneLast.table x y / ds
def signedHigh (x y : Nat) := raw LoneFirst.table x y / do' - 2*signedWin x y

/-- In fixed player-zero coordinates, low and high are disjoint. -/
def highMass (j i : Bool) (x y : Nat) :=
  (highProbability x y + sign i * sign j * signedHigh x y)/2

def lowMass (j i : Bool) (x y : Nat) :=
  (1 + sign i * sign j * signedWin x y)/2 - highMass j i x y

def joint (p : Schedule) (j : Bool) (x y : Nat) :=
  lowMass j false x y * p.low false + highMass j false x y * p.high false +
  lowMass j true x y * p.low true + highMass j true x y * p.high true

theorem total (j : Bool) (x y : Nat) :
    lowMass j false x y + highMass j false x y +
    lowMass j true x y + highMass j true x y = 1 := by
  simp only [lowMass,sign,if_true,Bool.false_eq_true,if_false]
  ring

theorem unpack (p : Schedule) (j : Bool) (x y : Nat) :
    p.model.price j x y = joint p j x y := by
  unfold Schedule.model Bundle.price
  simp only [mixS,mixO,Schedule.bonus,Schedule.mid,Schedule.basic,Schedule.premium,equity,
    joint,lowMass,highMass,highProbability,signedHigh,signedWin]
  simp only [sign,if_true,Bool.false_eq_true,if_false]
  ring

theorem under_rule (p : Schedule) (j : Bool) (ok : live x y) :
    value _ (fixedGame p.terms) (atBoard ok,j,()) = joint p j x y := by
  rw [Bundle.prescribed p.law _ ⟨x,y,ok,rfl⟩,← unpack]
  rfl

theorem positive (p : Schedule) (lo : ∀ i, 0 ≤ p.low i) (hi : ∀ i, 0 ≤ p.high i)
    (j : Bool) (ok : live x y) : 0 ≤ joint p j x y := by
  let game' := fixedGame p.terms
  have h : (fun _ => (0:ℝ)) ≤ T _ game' (fun _ => 0) := by
    intro s
    change 0 ≤ (rolls.map fun d => pay _ (fun _ => 0)
      (next p.terms s () d (rule s d))).sum / 36
    apply div_nonneg _ (by norm_num)
    have h (d : Roll) : 0 ≤ pay _ (fun _ => 0) (next p.terms s () d (rule s d)) := by
      by_cases e : finished (rule s d).val.2.swap
      · simp only [next,dif_pos e,pay,Sum.elim_inl,id,Schedule.terms]
        split
        · exact hi _
        exact lo _
      simp only [next,dif_neg e,pay,Sum.elim_inr,le_refl]
    simpa using (List.sum_le_sum (l:=rolls) (f:=fun _ => (0:ℝ))
      (g:=fun d => pay _ (fun _ => 0) (next p.terms s () d (rule s d))) (fun d _ => h d))
  rw [← under_rule p j ok]
  exact (enclose _ game' _ _ h (equation _ game').le).1 _

theorem masses (j i : Bool) (ok : live x y) :
    0 ≤ lowMass j i x y ∧ 0 ≤ highMass j i x y := by
  let f : Bool → ℝ := fun b => if i=b then 1 else 0
  have v : ∀ b, 0 ≤ f b := by intro b; unfold f; split <;> norm_num
  have l := positive ⟨f,fun _ => 0⟩ v (fun _ => le_rfl) j ok
  have u := positive ⟨fun _ => 0,f⟩ (fun _ => le_rfl) v j ok
  cases i <;> simpa [joint,f] using And.intro l u

#print axioms under_rule
#print axioms total
#print axioms masses
end
end DoubleSix.Lone
