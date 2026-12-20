import DoubleSix.FoldCut
import DoubleSix.Full

/-! A sharp restriction on simultaneous passes. Each pair of blocked
dice of one player gives a legal play for the opponent off the bar. -/
namespace DoubleSix.PassBlock
open Rules Full Fold Bear
variable {b : Board} {p d e n : ℕ}

def diceSet := dice.toFinset
def faces (b : Board) := diceSet.filter (stuck b)
def count (b : Board) := (faces b).card

theorem range (d : ℕ) : d ∈ diceSet ↔ 1 ≤ d ∧ d ≤ 6 := by
  simp [diceSet,dice]
  omega

theorem mem {d : ℕ} : d ∈ faces b ↔ (1 ≤ d ∧ d ≤ 6) ∧ stuck b d := by
  simp only [faces,Finset.mem_filter,range]

theorem at_most (b : Board) : count b ≤ 6 :=
  (Finset.card_le_card (Finset.filter_subset _ diceSet)).trans (by decide +kernel)

theorem blocks (v : Valid n b) (hp : p ∈ b.1) (pos : 0 < p) (far : ∀ q ∈ b.1, q ≤ p)
    (no : d ∈ faces b) : d < p ∧ 2 ≤ b.2.count (25-(p-d)) := by
  obtain ⟨⟨lo,hi⟩,a⟩ := mem.mp no
  have bound := v.2.2.1 _ hp
  have fail := a p (List.mem_range.mpr (by omega))
  have bar : 25 ∈ b.1 → p=25 := fun h => Nat.le_antisymm bound (far _ h)
  have w : d < p := by
    by_contra! small
    apply fail
    refine ⟨lo,hi,hp,pos,bound,bar,?_⟩
    rw [if_neg (not_lt.mpr small)]
    exact ⟨fun q hq => (far q hq).trans (by omega),.inr far⟩
  refine ⟨w,?_⟩
  by_contra! u
  exact fail ⟨lo,hi,hp,pos,bound,bar,by rw [if_pos w];omega⟩

theorem difference (v : Valid n b) (us : active b.1) (free : 25 ∉ b.2)
    (hd : d ∈ faces b) (he : e ∈ faces b) (lt : e < d) :
    d-e ∈ diceSet ∧ d-e ∉ faces b.swap := by
  obtain ⟨p,hp,pos,far⟩ := farthest us
  obtain ⟨dp,m⟩ := blocks v hp pos far hd
  obtain ⟨ep,k⟩ := blocks v hp pos far he
  have h := (mem.mp hd).1
  have l := (mem.mp he).1
  have bound := v.2.2.1 _ hp
  have x : 25-(p-d) ∈ b.2 := List.count_pos_iff.mp (by omega)
  have y : 25-(p-e) ∈ b.2 := List.count_pos_iff.mp (by omega)
  have z : p-e ∉ b.1 := fun yes => v.2.2.2.2 _ yes (by omega) (by omega) y
  refine ⟨(range _).mpr (by omega),?_⟩
  intro a
  apply (mem.mp a).2 (25-(p-d)) (List.mem_range.mpr (by omega))
  refine ⟨by omega,by omega,x,by omega,by omega,fun bad => (free bad).elim,?_⟩
  rw [if_pos (by omega : d-e<25-(p-d)),show 25-(25-(p-d)-(d-e))=p-e by omega]
  change b.1.count (p-e) ≤ 1
  rw [List.count_eq_zero_of_not_mem z]
  decide

theorem seven (v : Valid n b) (us : active b.1) (free : 25 ∉ b.2) :
    count b + count b.swap ≤ 7 := by
  by_cases ne : (faces b).Nonempty
  · let d := (faces b).max' ne
    have hd : d ∈ faces b := Finset.max'_mem _ ne
    let E := (faces b).erase d
    have lo (e : ℕ) (he : e ∈ E) : e < d :=
      lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase he)) (Finset.mem_erase.mp he).1
    let Z := E.image (fun e => d-e)
    have places : Z ⊆ diceSet \ faces b.swap := by
      intro m h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_sdiff.mpr (difference v us free hd (Finset.mem_of_mem_erase he) (lo e he))
    have length : Z.card = E.card := by
      apply Finset.card_image_of_injOn
      intro i hi k hk eq
      change d-i=d-k at eq
      have a := lo _ hi
      have c := lo _ hk
      omega
    have lim := Finset.card_le_card places
    have all : faces b.swap ⊆ diceSet := Finset.filter_subset _ _
    rw [length,Finset.card_sdiff all,show diceSet.card=6 by decide +kernel] at lim
    have er : E.card = count b - 1 := Finset.card_erase_of_mem hd
    have cap := at_most b.swap
    change E.card ≤ 6 - count b.swap at lim
    omega
  have z : count b = 0 := by rw [count,Finset.not_nonempty_iff_eq_empty.mp ne];rfl
  have := at_most b.swap
  omega

theorem twelve (v : Valid n b) (live : ¬finished b) (h : 25 ∉ b.1 ∨ 25 ∉ b.2) :
    count b * count b.swap ≤ 12 := by
  have bound : count b + count b.swap ≤ 7 := by
    rcases h with l|r
    · rw [add_comm]
      exact seven (valid_swap v) (by by_contra z;exact live (.inr z)) l
    exact seven v (by by_contra z;exact live (.inl z)) r
  have table : ∀ i ∈ List.range 7, ∀ k ∈ List.range 7, i+k ≤ 7 → i*k ≤ 12 := by decide +kernel
  exact table _ (List.mem_range.mpr (Nat.lt_succ_of_le (at_most b))) _ (List.mem_range.mpr (Nat.lt_succ_of_le (at_most b.swap))) bound

def sharpSide : Board :=
  ([18,18,19,19,20,20,25,0,0,0,0,0,0,0,0],[1,1,2,2,3,3,4,4,11,0,0,0,0,0,0])

theorem sharp : Valid 15 sharpSide ∧ ¬finished sharpSide ∧ 25 ∉ sharpSide.2 ∧
    count sharpSide = 4 ∧ count sharpSide.swap = 3 := by
  unfold Rules.Valid finished active
  decide +kernel

#print axioms difference
#print axioms twelve
#print axioms sharp
end DoubleSix.PassBlock
