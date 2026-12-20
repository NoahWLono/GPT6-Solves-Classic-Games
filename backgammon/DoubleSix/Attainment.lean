import DoubleSix.Integrable
import DoubleSix.Extremal

/-! Guarded attainment in the positive-cost expression model. The player
being certified always maximizes in these expressions. For the second
player the dual system reverses choices and negates terminal rewards. -/
namespace DoubleSix.Attainment
open DoubleSix.Unlimited DoubleSix.Extremal
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Executable (embed)
open Set

variable (j : Bool) (size : Fifteen) (player : Bool)

def strategy := Monitor.policy (system j player) (certificate j size player)

noncomputable def signed := Piecewise.cast (certificate j size player).x

theorem money_positive (s : Node) : Piecewise.Positive (system j player s) := by
  cases player
  · exact Circuit.positive _ _
  · exact Piecewise.positive_dual _ (Circuit.positive j s)

theorem selected : signed j size player =
    if player then -embed (upper j size) else embed (lower j size) := by
  cases player
  · rfl
  · funext s; simp [signed,Piecewise.cast,upper,embed]

theorem bounded (s : Node) : |signed j size player s| ≤ 3 := by
  obtain ⟨a,b,l,u,least,great,_⟩ := models j
  have low (i : Node) : -3 ≤ a i := l.start i
  have high (i : Node) : b i ≤ 3 := by
    have bd : -3 ≤ -(b i) := u.start i
    linarith
  have le : a ≤ b := least.2 great.1
  cases player
  · have h : signed j size false = a :=
      Search.sound _ _ (covers size) l _ (passes j size false)
    rw [h]
    exact abs_le.mpr ⟨low s,(le s).trans (high s)⟩
  · have h : signed j size true = -b :=
      Search.sound _ _ (covers size) u _ (passes j size true)
    rw [h,Pi.neg_apply,abs_neg]
    exact abs_le.mpr ⟨(low s).trans (le s),high s⟩

theorem safe : Flow.Secures (strategy j size player) (signed j size player) := by
  have good := (Search.check _ _ (covers size) _).mp (passes j size player)
  exact Flow.integrable (Monitor.policy_correct _ (money_positive j player) _ good)
    (bounded j size player)

/-- The two policies need not have equal and opposite guarantees. Each
achieves the corresponding extremum, with a uniform first-moment
bound on the total absolute contribution. -/
theorem main :
    IsLeast {x | F j x = x} (signed j size false) ∧
    IsGreatest {x | F j x = x} (-signed j size true) ∧
    IsLUB (range (Personal.normalized false j)) (signed j size false) ∧
    IsGLB (range (Personal.normalized true j)) (-signed j size true) ∧
    ∀ t, Flow.Secures (strategy j size t) (signed j size t) := by
  obtain ⟨l,u,a,b⟩ := solves j size
  refine ⟨?_,?_,?_,?_,safe j size⟩
  · exact l
  · rw [selected,if_pos rfl,neg_neg]; exact u
  · exact a
  · rw [selected,if_pos rfl,neg_neg]; exact b

#print axioms safe
#print axioms main
end DoubleSix.Attainment
