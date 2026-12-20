import DoubleSix.LoneLabels

/-! The last man of fifteen, and the one-original-checker variant
encoded with fourteen inert off checkers. The same prescription
works throughout the exact interval of two-tier prizes. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Last (board pad)

def prices (p q : ℝ) : Terms Unit where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win j _ l := sign j * if l.any (fun y => 19≤y) then q else p

theorem prices_law (p q : ℝ) : WinLaw (prices p q) (mixS p q) (mixO p q) := by
  refine ⟨fun _ => rfl,?_⟩
  intro j y _ _
  rw [mix_prize]
  simp [prices,pad,List.any_eq_true,List.mem_replicate]

theorem invisible (p q : ℝ) : Symmetry.Invisible (prices p q) := by
  intro j _ a b h
  simp only [prices,List.any_eq_true,h.mem_iff]

theorem interval (p q : ℝ) :
    Optimal (prices p q) ↔ p*lower ≤ q ∧ q ≤ p*upper :=
  exact_interval (prices_law p q)

theorem last_law : WinLaw cubeless (1/ds) 0 := by
  refine ⟨fun _ => rfl,?_⟩
  intro j y _ _
  have one : purse (1/ds) 0 y = 1 := by
    change 1/ds*ds + 0*_*_ = 1
    rw [div_mul_cancel₀ _ ds_pos.ne',zero_mul,zero_mul,add_zero]
  rw [one]
  simp [cubeless,Cube.factor,pad,List.mem_replicate,sign]

theorem last_visible : Symmetry.Invisible cubeless := by
  intro _ _ _ _ h
  simp only [cubeless,factor_perm h]

theorem original_law : WinLaw (prices 2 3) 0 (1/do') := by
  have base := prices_law 2 3
  rw [mixS,mixO,show (3:ℝ)*2-2*3=0 by norm_num,zero_div,
    show (3:ℝ)-2=1 by norm_num] at base
  exact base

theorem supported_both {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : Cone a b := by
  constructor <;> unfold gap <;> positivity

theorem singles : Cone (1/ds) 0 := supported_both (div_nonneg zero_le_one ds_pos.le) le_rfl
theorem triples : Cone 0 (1/do') := supported_both le_rfl (div_nonneg zero_le_one do_pos.le)

def lastPolicy := advice last_visible last_law singles
def originalPolicy := advice (invisible 2 3) original_law triples

variable {s : State Unit} {x y : Nat} {r : Terms Unit} {a b : ℝ}

theorem guarantee (vis : Symmetry.Invisible r) (law : WinLaw r a b) (cone : Cone a b)
    (ok : live x y) (eq : Perm (board 14 (x,y)) s.1.val) (v : ℝ) :
    let plan := advice vis law cone
    let price := sign s.2.1 * equity a b x y
    (LimitReward _ (game r) (fun _ q => q=plan.player true) s v → v ≤ price) ∧
    (LimitReward _ (game r) (fun p _ => p=plan.player false) s v → price ≤ v) := by
  have bound := (advice vis law cone).security s v
  rw [evaluate law vis cone ok eq] at bound
  exact bound

theorem standard (ok : live x y) (eq : Perm (board 14 (x,y)) s.1.val) :
    value _ (game cubeless) s = sign s.2.1 * (raw LoneLast.table x y / ds) ∧
    Optimal cubeless := by
  refine ⟨?_,optimal last_law singles⟩
  rw [evaluate last_law last_visible singles ok eq,equity]
  ring

theorem original (ok : live x y) (eq : Perm (board 14 (x,y)) s.1.val) :
    value _ (game (prices 2 3)) s = sign s.2.1 * (raw LoneFirst.table x y / do') ∧
    Optimal (prices 2 3) := by
  refine ⟨?_,optimal original_law triples⟩
  rw [evaluate original_law (invisible _ _) triples ok eq,equity]
  ring

#print axioms interval
#print axioms guarantee
#print axioms standard
#print axioms original
end
end DoubleSix.Lone
