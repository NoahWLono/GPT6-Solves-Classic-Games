import DoubleSix.LoneAdjust

/-! Payment to player zero may be specified separately in all
four cases. In particular these may be lower-score probabilities. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)

structure Schedule where
  low : Bool → ℝ
  high : Bool → ℝ

namespace Schedule
variable (p : Schedule) {s : State Unit} {x y : Nat}

def basic := (p.low false - p.low true) / 2
def premium := (p.high false - p.high true) / 2
def mid := (p.low false + p.low true) / 2
def bonus := (p.high false + p.high true) / 2 - p.mid

def model : Bundle :=
  ⟨mixS p.basic p.premium,mixO p.basic p.premium,p.bonus / LoneHigh.table.scale,p.mid⟩

def terms : Terms Unit where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win j _ l := if l.any (fun y => 19≤y) then p.high j else p.low j

theorem law : p.model.Law p.terms := by
  refine ⟨fun _ => rfl,?_⟩
  intro j y _ _
  have h : (0:ℝ) < LoneHigh.table.scale := Nat.cast_pos.mpr LoneHigh.sound.1
  simp only [terms,Bundle.award,model,mix_prize,div_mul_cancel₀ _ h.ne']
  simp [pad,List.any_eq_true,List.mem_replicate]
  cases j <;> split <;> simp only [basic,premium,bonus,mid,sign,Bool.false_eq_true,
    if_true,if_false] <;> ring

theorem invisible : Symmetry.Invisible p.terms := by
  intro j _ u v h
  simp only [terms,List.any_eq_true,h.mem_iff]

theorem exact_test : Optimal p.terms ↔ p.model.Passes := Bundle.sharp_test p.law

def plan (h : p.model.Passes) :=
  program p.invisible p.law.1 (p.exact_test.mpr h)

theorem exact_price (h : p.model.Passes) (ok : live x y)
    (eq : Perm (board 14 (x,y)) s.1.val) :
    value _ (game p.terms) s = p.model.price s.2.1 x y := by
  let t : State Unit := (atBoard ok,s.2.1,())
  have same : value _ (game p.terms) t = value _ (game p.terms) s :=
    Symmetry.value_eq p.invisible (atBoard ok) s.1 eq s.2.1 ()
  rw [← same,Bundle.correct p.law h t ⟨x,y,ok,rfl⟩]
  rfl

theorem security (h : p.model.Passes) (ok : live x y)
    (eq : Perm (board 14 (x,y)) s.1.val) (v : ℝ) :
    (LimitReward _ (game p.terms) (fun _ q => q=(p.plan h).player true) s v →
      v ≤ p.model.price s.2.1 x y) ∧
    (LimitReward _ (game p.terms) (fun q _ => q=(p.plan h).player false) s v →
      p.model.price s.2.1 x y ≤ v) := by
  have bound := (p.plan h).security s v
  rw [p.exact_price h ok eq] at bound
  exact bound

#print axioms exact_test
#print axioms exact_price
#print axioms security
end Schedule
end
end DoubleSix.Lone
