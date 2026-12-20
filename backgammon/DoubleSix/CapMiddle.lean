import DoubleSix.CapSequence

/-! A symmetric cap is between the two personal caps even when
either player might be the first to offer. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Coordinate DoubleSix.Unlimited
open DoubleSix.Personal (Levels actual permit seed normalized)
noncomputable section
variable {k n : ℕ} {p q : Bool} {c : Levels k} {d : Capped k}

theorem middle_chip (eq : actual q c = decode d) :
    Personal.stake c = chips d := by
  have e := congrArg Cube.Cube.exponent eq
  change (decode c).exponent = (decode d).exponent at e
  simp [Personal.stake,chips,Cube.stake,e]

theorem middle_win (eq : actual q c = decode d) (j p : Bool) (l : Side) :
    (Personal.money q j k).win p c l = (Full.money k j).win p d l := by
  have own : Personal.owner q c = (decode d).owner := by
    have h := congrArg Cube.Cube.owner eq
    exact h
  simp only [Full.money,layer,Personal.money,Executable.terms,unitRoll,middle_chip eq,own]
  have same : Cube.factor l j
      ⟨if (decode d).owner.isSome then 1 else 0,(decode d).owner⟩ =
      Cube.factor l j (decode d) := rfl
  cases p <;> simp [same,chips]

theorem middle_offer (eq : actual q c=decode d) :
    (eligible p d = true → permit q p c = true) ∧
    (p=q → permit q p c = true → eligible p d = true) := by
  have e := congrArg Cube.Cube.exponent eq
  have o := congrArg Cube.Cube.owner eq
  change Personal.e c = (decode d).exponent at e
  change Personal.owner q c = (decode d).owner at o
  simp only [permit,eligible,decide_eq_true_eq,e,o]
  exact ⟨fun h => ⟨h.2,Or.inr h.1⟩,fun a h => ⟨h.2.resolve_left (not_not.mpr a),h.1⟩⟩

theorem middle_step (eq : actual q c=decode d) (ok : eligible p d=true) (j : Bool) :
    idUnit.eval ((Personal.money q j k).pass p c) =
        idUnit.eval ((Full.money k j).pass p d) ∧
      actual q (accept p c) = decode (accept p d) := by
  constructor
  · cases p <;> simp [Full.money,layer,Personal.money,id_eval,middle_chip eq,chips]
  have yes := middle_offer eq |>.1 ok
  simp only [eligible,decide_eq_true_eq] at ok
  rw [Personal.accepted q yes,eq,accept_spec _ _ ok.1]

theorem left (k : ℕ) (j : Bool) :
    Twin (Personal.money false j k) (Full.money k j)
      (fun c d => actual false c = decode d) idUnit idUnit := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d a p l
      simp [quiet,middle_win a]
    intro c d a ok
    have b := (middle_offer (p:=false) a).2 rfl ok
    have w := middle_step a b j
    exact Or.inr ⟨by simpa only [quiet,Full.money,layer,Bool.and_true] using b,w.1.le,w.2⟩
  intro c d a ok
  change (eligible true d && true)=true at ok
  rw [Bool.and_true] at ok
  have w := middle_step a ok j
  exact ⟨(middle_offer a).1 ok,w.1.le,w.2⟩

theorem right (k : ℕ) (j : Bool) :
    Twin (Full.money k j) (Personal.money true j k)
      (fun d c => actual true c = decode d) idUnit idUnit := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro d c a p l
      simp [quiet,middle_win a]
    intro d c a ok
    change (eligible false d && true)=true at ok
    rw [Bool.and_true] at ok
    have w := middle_step a ok j
    exact Or.inr ⟨(middle_offer a).1 ok,w.1.ge,w.2⟩
  intro d c a ok
  have b := (middle_offer (p:=true) a).2 rfl ok
  have w := middle_step a b j
  exact ⟨by simpa only [Full.money,layer,Bool.and_true] using b,w.1.ge,w.2⟩

def first (n : ℕ) (s : Node) : Capped (n+1) :=
  s.2.2.map (fun t => (⟨0,by omega⟩,t))

theorem same (q : Bool) (n : ℕ) (s : Node) :
    actual q (seed n s).2.2 = decode (first n s) := by
  have le := Personal.seed_level n s
  have h : Personal.e (seed n s).2.2 < n+1+1 := by omega
  unfold actual Personal.owner
  rw [if_pos h]
  rcases s with ⟨b,p,_|i⟩ <;> rfl

def symmetric (j : Bool) (n : ℕ) (s : Node) := bounded j s.1 s.2.1 (first n s)

theorem bracket (j : Bool) (n : ℕ) :
    normalized false j n ≤ symmetric j n ∧ symmetric j n ≤ normalized true j n := by
  constructor
  · intro s
    have a := (left _ j).values (i:=0) (j:=0) le_rfl (same false n s) s.1 s.2.1
    rw [id_eval,id_eval] at a
    rw [normalized,middle_chip (same false n s)]
    exact div_le_div_of_nonneg_right a (positive _).le
  intro s
  have a := (right _ j).values (i:=0) (j:=0) le_rfl (same true n s) s.1 s.2.1
  rw [id_eval,id_eval] at a
  rw [normalized,middle_chip (same true n s)]
  exact div_le_div_of_nonneg_right a (positive _).le

#print axioms bracket
end
end DoubleSix.CapParity
