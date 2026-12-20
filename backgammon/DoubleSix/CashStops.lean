import DoubleSix.CashBoard

/-! The same 1260-turn survival bound applies to these turn trees no
matter how many offers are taken. This is a probability statement,
before multiplying by any stakes. -/
namespace DoubleSix.Cash.Board
open DoubleSix.Full DoubleSix.Unlimited DoubleSix.Arena
open DoubleSix.Bear (rolls)
open DoubleSix.Rules (Survival Roll rho uniform_tail rho_range)
open Function
noncomputable section

theorem roll_risk (j : Bool) (s : Node) (x : Node → ℝ) {n : ℕ}
    (h : ∀ t, Survival n t.1.val (x t)) :
    Survival (n+1) s.1.val (risk x (roll j s)) := by
  rw [roll,mean _ (risk x) (fun _ _ _ => rfl) _ dice,Bear.mass.1,Nat.cast_ofNat]
  have d (r : Roll) : ∃ l : Shot s r,
      risk x (checkers j s r) = risk x (finish l) :=
    branches_risk finish x (menu j s r)
  let choose := fun r => Classical.choose (d r)
  refine Survival.turn s.1.property.2.2 (fun r => risk x (checkers j s r))
    (fun r => (choose r).play) (fun r => (choose r).legal) ?_
  intro r _
  change Survival n (choose r).play.2.swap (risk x (checkers j s r))
  rw [show risk x (checkers j s r) = risk x (finish (choose r)) from Classical.choose_spec (d r)]
  unfold finish
  cases e : (choose r).target with
  | inl z => exact .out _ _
  | inr t =>
    have a := h t
    have b : t.1.val = (choose r).play.2.swap := (choose r).follows t e
    rw [b] at a
    exact a

theorem risk_max {k b x y} (a : Survival k b x) (c : Survival k b y) :
    Survival k b (max x y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h];exact c
  rw [max_eq_left h];exact a

theorem realization (j : Bool) (n : ℕ) (s : Node) :
    Survival n s.1.val (survive (table j) n s) := by
  induction n generalizing s with
  | zero => exact .cutoff s.1.property.2.2
  | succ n ih =>
    let x := survive (table j) n
    have eq : survive (table j) (n+1) s = risk x (table j s) := by
      unfold survive
      rw [iterate_succ_apply']
      rfl
    rw [eq,table]
    split
    · change Survival _ _ (max (risk x (roll j s))
        (max 0 (1*risk x (roll j (afterTake s)))))
      rw [one_mul]
      exact risk_max (roll_risk j s x ih)
        (risk_max (.out _ _) (roll_risk j (afterTake s) x ih))
    exact roll_risk j s x ih

theorem certificate (j : Bool) : Cash.Rules (table j) := by
  refine ⟨fun s => (legal j s).1,fun i s => (legal j s).2.1 i,
    fun B p s => (legal j s).2.2 B p,1260,rho,rho_range.2,?_⟩
  intro s
  have b := uniform_tail 1 s.1.val _ s.1.property.1 s.1.property.2.1 (realization j 1260 s)
  rw [pow_one] at b
  exact b

#print axioms certificate
end
end DoubleSix.Cash.Board
