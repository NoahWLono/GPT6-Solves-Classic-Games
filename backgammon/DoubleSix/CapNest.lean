import DoubleSix.CapOwned

/-! Raising a personal ceiling can only help the constrained player.
Both restrictions converge monotonically from outside the normalized
solution set, even at centered states. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Coordinate DoubleSix.Unlimited
open DoubleSix.Personal (Levels actual permit seed normalized)
noncomputable section

def idUnit : Units := ⟨1,0,zero_le_one⟩
theorem id_eval (x : ℝ) : idUnit.eval x = x := by simp [idUnit, Units.eval]

variable {k m n : ℕ} {q p : Bool} {c : Levels m} {d : Levels n}

theorem same_size (h : actual q c = actual q d) :
    Personal.stake c = Personal.stake d := by
  have g : (decode c).exponent = (decode d).exponent := by
    have z := congrArg Cube.Cube.exponent h
    exact z
  simp [Personal.stake,Cube.stake,g]

theorem relax (le : p=q → m≤n) (eq : actual q c=actual q d)
    (ok : permit q p c = true) :
    permit q p d = true ∧ actual q (accept p c) = actual q (accept p d) := by
  have u : Personal.e c = Personal.e d := by
    have z := congrArg Cube.Cube.exponent eq
    exact z
  have v : Personal.owner q c = Personal.owner q d := congrArg Cube.Cube.owner eq
  have yes : permit q p d = true := by
    simp only [permit,decide_eq_true_eq,← v,← u] at *
    refine ⟨ok.1,?_⟩
    by_cases a : p=q
    · exact Or.inr ((ok.2.resolve_left (not_not.mpr a)).trans_le (le a))
    exact Or.inl a
  exact ⟨yes,by rw [Personal.accepted q ok,Personal.accepted q yes,eq]⟩

theorem personal_comparison (j : Bool) (lo : false=q → m≤n) (hi : true=q → n≤m) :
    Twin (Personal.money q j m) (Personal.money q j n)
      (fun c d => actual q c=actual q d) idUnit idUnit := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d cd p l
      have eq : Personal.owner q c=Personal.owner q d := congrArg Cube.Cube.owner cd
      simp [quiet,Personal.money,eq,same_size cd]
    intro c d cd ok
    obtain ⟨yes,next⟩ := relax lo cd ok
    exact Or.inr ⟨yes,by simp [quiet,Personal.money,same_size cd],next⟩
  intro c d cd ok
  obtain ⟨yes,next⟩ := relax hi cd.symm ok
  exact ⟨yes,by simp [Personal.money,same_size cd],next.symm⟩

theorem seed_same (q : Bool) (s : Node) (m n : ℕ) :
    actual q (seed m s).2.2 = actual q (seed n s).2.2 := by
  have e : Personal.e (seed m s).2.2=Personal.e (seed n s).2.2 := by
    rcases s with ⟨b,p,_|i⟩ <;> rfl
  have o : Personal.owner q (seed m s).2.2 = Personal.owner q (seed n s).2.2 :=
    congrArg (fun x : Node => x.2.2)
      ((Personal.seed_proj q m s).trans (Personal.seed_proj q n s).symm)
  rw [actual,actual,e,o]

theorem comparison (j : Bool) (lo : false=q → m≤n) (hi : true=q → n≤m) :
    normalized q j m ≤ normalized q j n := by
  intro s
  have eq := seed_same q s m n
  have a := (personal_comparison j (fun h => Nat.succ_le_succ (lo h))
    (fun h => Nat.succ_le_succ (hi h))).values (i:=0) (j:=0) le_rfl eq s.1 s.2.1
  rw [id_eval,id_eval] at a
  unfold normalized
  rw [same_size eq]
  exact div_le_div_of_nonneg_right a (Personal.pos _).le

theorem ascending (j : Bool) : Monotone (normalized false j) :=
  fun _ _ h => comparison j (fun _ => h) (by simp)

theorem descending (j : Bool) : Antitone (normalized true j) :=
  fun _ _ h => comparison j (by simp) (fun _ => h)

#print axioms ascending
#print axioms descending
end
end DoubleSix.CapParity
