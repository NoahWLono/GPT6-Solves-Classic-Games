import DoubleSix.RankSweep
import DoubleSix.FoldWindow

/-! Orient the board by permanent names and weight one player's pips by
25. Every dependency after a nonempty turn changes rank strictly.
Increases require hitting the designated player. -/
namespace DoubleSix.BarRank
open Rules Full Unlimited
open Bear (rolls dice)
variable {b z : Board} {d p : ℕ} {tr : Path} {ds : List ℕ}

def number (b : Board) (i : Bool) :=
  if i then 25*b.2.sum+b.1.sum else 25*b.1.sum+b.2.sum

def rank (s : Node) := number s.1.val s.2.1
def seed (s : Node) := s.2.1=false ∧ 25 ∈ s.1.val.1

theorem step (a : Allows b d p) :
    b.2.sum ≤ (applyStep b d p).2.sum ∧ (applyStep b d p).2.sum ≤ b.2.sum+24 := by
  by_cases h : blot b d p
  · have m : 25-(p-d) ∈ b.2 := List.count_pos_iff.mp (by rw [h.2];decide)
    have e := Race.erase_sum id m
    simp at e
    simp only [applyStep,if_pos h,List.sum_cons]
    have k := a.2.2.2.2.1
    have y := a.1
    omega
  simp [applyStep,h]

theorem path (a : Prefix b ds tr z) :
    b.2.sum ≤ z.2.sum ∧ 25*z.1.sum+z.2.sum+tr.length ≤ 25*b.1.sum+b.2.sum := by
  induction a with
  | nil => simp
  | @more b d p ds tr z m _ ih =>
    have u := step m
    have e := Race.erase_sum id m.2.2.1
    simp at e
    have g : (applyStep b d p).1.sum < b.1.sum := by
      have k := m.2.2.2.1
      have dpos := m.1
      simp only [applyStep,List.sum_cons]
      omega
    simp only [List.length_cons]
    omega

theorem rolled {r : Roll} (h : r ∈ rolls) (o : ds ∈ orders r.1 r.2) : ds.sum ≤ 24 := by
  obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp w
  have a : i ≤ 6 := ((PassBlock.range _).mp (List.mem_toFinset.mpr hi)).2
  have c : k ≤ 6 := ((PassBlock.range _).mp (List.mem_toFinset.mpr hk)).2
  simp only [orders] at o
  split at o <;> simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at o
  · rw [o];simp;omega
  rcases o with rfl|rfl <;> simp <;> omega

theorem edge {r : Roll} {u : Result} (h : r ∈ rolls)
    (legal : u ∈ moves b r.1 r.2) (go : PassBlock.idle b r = false) (i : Bool) :
    number u.2.swap (!i) < number b i ∨
      (number b i < number u.2.swap (!i) ∧ i=true ∧ 25 ∈ u.2.2) := by
  have nz : u.1 ≠ [] := by
    intro a
    have w : PassBlock.idle b r = true := (PassBlock.iff_empty legal).mpr a
    rw [go] at w
    contradiction
  have large := List.length_pos_of_ne_nil nz
  obtain ⟨l,o,f⟩ := ((moves_iff _ _ _ _).mp legal).1
  have k := rolled h o
  have u1 := Fold.available f
  have q := path f
  cases i
  · left
    simp only [number,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      Prod.fst_swap,Prod.snd_swap]
    omega
  simp only [number,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    Prod.fst_swap,Prod.snd_swap,true_and]
  by_cases free : 25 ∈ u.2.2
  · by_cases eq : b.2.sum = u.2.2.sum
    · left;omega
    right
    exact ⟨by omega,free⟩
  have w := (Fold.walk f free).1
  rw [w]
  omega

#print axioms edge
end DoubleSix.BarRank
