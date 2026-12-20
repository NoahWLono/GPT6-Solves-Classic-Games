import DoubleSix.StaticFaces
import Mathlib.Data.Finset.Prod

/-! Exact count of empty turns and the associated two-pass multiplier. -/
namespace DoubleSix.PassBlock
open Rules Full Fold
open Bear (rolls dice)
variable {b : Board} {d e : ℕ} {z : Result}

def idle (b : Board) (r : Roll) := decide (stuck b r.1 ∧ stuck b r.2)
def offDice (b : Board) := rolls.filter (idle b)
noncomputable def weight (b : Board) : ℝ := (count b : ℝ)^2/36

theorem empty (h : z ∈ moves b d e) (u : idle b (d,e)) : z = ([],b) := by
  obtain ⟨l,ord,pr⟩ := ((moves_iff _ _ _ _).mp h).1
  obtain ⟨x,y⟩ := (of_decide_eq_true u : stuck b d ∧ stuck b e)
  rcases z with ⟨tr,q⟩
  change Prefix b l tr q at pr
  cases pr with
  | nil => rfl
  | @more _ a p ds _ _ ok _ =>
    have yes : a=d ∨ a=e := by
      unfold orders at ord
      split at ord <;> simp at ord <;> tauto
    have lim : p ∈ List.range 26 := List.mem_range.mpr (Nat.lt_succ_of_le ok.2.2.2.2.1)
    rcases yes with rfl|rfl
    · exact (x _ lim ok).elim
    exact (y _ lim ok).elim

theorem iff_empty (h : z ∈ moves b d e) : idle b (d,e) ↔ z.1 = [] := by
  refine ⟨fun a => congrArg Prod.fst (empty h a),fun p => ?_⟩
  apply decide_eq_true
  exact ⟨pass_first ((moves_iff _ _ _ _).mp h) p,
    pass_first ((moves_iff _ _ _ _).mp ((swap_roll _ _ _ _).mp h)) p⟩

theorem plays (b : Board) : (offDice b).length = (count b)^2 := by
  have nd : rolls.Nodup := by decide +kernel
  have sq : (offDice b).toFinset = faces b ×ˢ faces b := by
    ext ⟨a,c⟩
    simp [offDice,faces,diceSet,rolls,idle]
    tauto
  rw [← List.toFinset_card_of_nodup (show (offDice b).Nodup from nd.filter (idle b)),sq,Finset.card_product,pow_two,count]

theorem entry (bar : 25 ∈ b.1) (hd : d ∈ diceSet) :
    d ∈ faces b ↔ 2 ≤ b.2.count d := by
  have du : d<25 := by have := ((range _).mp hd).2;omega
  have z := show 25-(25-d)=d by omega
  constructor
  · intro no
    by_contra! k
    apply (mem.mp no).2 25 (by decide)
    exact ⟨((range _).mp hd).1,((range _).mp hd).2,bar,by decide,le_rfl,fun _ => rfl,
      by rw [if_pos du,z];omega⟩
  intro k
  refine Finset.mem_filter.mpr ⟨hd,?_⟩
  intro p _ ok
  obtain rfl := (reentry ok bar).1
  have x := ok.2.2.2.2.2.2
  rw [if_pos du,z] at x
  omega

theorem escape (a : Allows b d 25) : count b ≤ 5 := by
  have ok : d ∈ diceSet := (range _).mpr ⟨a.1,a.2.1⟩
  have free : d ∉ faces b := fun n => (mem.mp n).2 25 (by decide) a
  have lt : faces b ⊂ diceSet :=
    ⟨Finset.filter_subset _ _,fun sub => free (sub ok)⟩
  have h := Finset.card_lt_card lt
  rw [show diceSet.card=6 by decide +kernel] at h
  unfold count
  omega

theorem bound (v : Position) : count v.val * count v.val.swap ≤ 30 := by
  by_cases first : 25 ∈ v.val.1
  · by_cases second : 25 ∈ v.val.2
    · rcases v.property.2.1 first second with ⟨_,a⟩|⟨_,a⟩
      · exact Nat.mul_le_mul (escape a) (at_most _)
      exact Nat.mul_le_mul (at_most _) (escape a)
    exact (twelve v.property.1 v.property.2.2 (.inr second)).trans (by decide)
  exact (twelve v.property.1 v.property.2.2 (.inl first)).trans (by decide)

theorem prob (b : Board) : 0 ≤ weight b ∧ weight b ≤ 1 := by
  have h : (count b:ℝ) ≤ 6 := by exact_mod_cast at_most b
  unfold weight
  exact ⟨by positivity,by nlinarith [show (0:ℝ)≤count b by positivity]⟩

theorem product {n : ℕ} (h : count b * count b.swap ≤ n) :
    weight b * weight b.swap ≤ (n:ℝ)^2/1296 := by
  have k : (count b:ℝ)*count b.swap ≤ n := by exact_mod_cast h
  have m := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow] at m
  unfold weight
  linarith

theorem transient (v : Position) : weight v.val * weight v.val.swap < 1 := by
  apply lt_of_le_of_lt (product (bound v))
  norm_num

theorem multiplier (v : Position) (h : 25 ∉ v.val.1 ∨ 25 ∉ v.val.2) :
    4 * (weight v.val * weight v.val.swap) ≤ 4/9 := by
  have t := product (twelve v.property.1 v.property.2.2 h)
  norm_num at t
  linarith

#print axioms iff_empty
#print axioms plays
#print axioms transient
#print axioms multiplier
end DoubleSix.PassBlock
