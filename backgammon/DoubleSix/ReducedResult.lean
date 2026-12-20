import DoubleSix.Reduced1
import DoubleSix.Reduced2
import DoubleSix.ReducedStrong

namespace DoubleSix.Reduced
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

theorem four : Strong 1 H1.data := strong H1.replay
theorem eight : Strong 2 H2.data := strong H2.replay

-- At either ordered, unequal opening throw, the roller chooses z
-- (recorded in the next player's frame) with equity n / d.
def Opener (h : Nat) (t : Data) (b z : Board) (s : Bool) (n d : Nat) : Prop :=
  legal h b ∧ 0 < d ∧ ∀ r ∈ ([(1,2),(2,1)] : List Roll),
    choose h t s b r = z ∧
    best h t s b r * d + n * t.scale s = 3 * t.scale s * d
instance (h : Nat) (t : Data) (b z : Board) (s : Bool) (n d : Nat) :
    Decidable (Opener h t b z s n d) := by unfold Opener; infer_instance

theorem start4_normal :
    Opener 1 H1.data ((3,4),(3,4)) ((4,5),(2,2)) false
      448530899
      698475375 := by decide +kernel

theorem start4_singles :
    Opener 1 H1.data ((3,4),(3,4)) ((4,5),(2,2)) true
      298454531
      1396950750 := by decide +kernel

theorem start8_normal :
    Opener 2 H2.data ((7,8),(7,8)) ((7,8),(6,6)) false
      275966944832244687692652149164387874492496297608980886850011070762975587204879722800546615134826654872374558547531
      630103875690252594257751650165137185057158657554766975876926236284003078735712715351131402126684951648702710323200 := by decide +kernel

theorem start8_singles :
    Opener 2 H2.data ((7,8),(7,8)) ((7,8),(6,6)) true
      1060486186483515666635908918851054978970410527355474494452166596261573265890475451070208324765096979195775862205986759
      5211215396485889276197460384320924868275751659154883127664122837640072741465072525071371064658432091589844226638294400 := by decide +kernel

#print axioms four
#print axioms eight
#print axioms start8_normal
end DoubleSix.Reduced
