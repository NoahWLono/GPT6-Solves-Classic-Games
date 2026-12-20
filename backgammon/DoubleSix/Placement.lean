import DoubleSix.Bags
import DoubleSix.Previous

/-! Relate finite words to exactly the static rules domain. No
reachability-from-the-opening assumption is used. -/
namespace DoubleSix.Static
open DoubleSix.Rules

def cells (b : Board) : Profile := fun i => (histogram front b.1 i,histogram back b.2 i)
def tag (b : Board) := put (cells b) 24
def shape (n : ℕ) (b : Board) :=
  b.1.length = n ∧ b.2.length = n ∧ onBoard b.1 ∧ onBoard b.2
def live (n : ℕ) (b : Board) := Valid n b ∧ unlocked b ∧ ¬finished b
def noMix (b : Board) := ∀ i ∈ b.1, 0 < i → i < 25 → 25-i ∉ b.2
def closed (l : Side) := ∀ d, 0 < d → d ≤ 6 → 2 ≤ l.count d

theorem cell_point {i : ℕ} (b : Board) (e : 0 < i) :
    cells b i = (b.1.count i,b.2.count (25-i)) := by
  simp [cells,histogram,front,back,show i ≠ 0 by omega]

theorem mixing (b : Board) : each 24 (clear (cells b)) ↔ noMix b := by
  constructor
  · intro h i m e a
    have k := h i e (by omega)
    rw [clear,cell_point _ e] at k
    exact List.not_mem_of_count_eq_zero (k.resolve_left (List.count_pos_iff.mpr m).ne')
  · intro h i e a
    rw [clear,cell_point _ e]
    by_cases m : i ∈ b.1
    · exact .inr (List.count_eq_zero_of_not_mem (h i m e (by omega)))
    · exact .inl (List.count_eq_zero_of_not_mem m)

theorem closing (b : Board) :
    each 24 (shut (cells b)) ↔ closed b.1 ∧ closed b.2 := by
  constructor
  · intro h
    constructor
    · intro d u l
      have t := h d u (by omega)
      rw [shut,cell_point _ u] at t
      exact t.1 l
    · intro d u l
      have t := h (25-d) (by omega) (by omega)
      rw [shut,cell_point _ (by omega),show 25-(25-d)=d by omega] at t
      exact t.2 (by omega)
  · rintro ⟨x,y⟩ d u l
    rw [shut,cell_point _ u]
    exact ⟨x _ u,fun j => y _ (by omega) (by omega)⟩

theorem can_enter {b : Board} (h : 25 ∈ b.1) : (∃ d, Allows b d 25) ↔ ¬closed b.2 := by
  constructor
  · rintro ⟨d,e,l,_,_,_,_,k⟩ no
    rw [if_pos (by omega),show 25-(25-d)=d by omega] at k
    have := no d e l
    omega
  · intro no
    by_contra fail
    apply no
    intro d e l
    by_contra a
    refine fail ⟨d,e,l,h,by decide,le_rfl,fun _ => rfl,?_⟩
    rw [if_pos (by omega),show 25-(25-d)=d by omega]
    omega

theorem safe (b : Board) : unlocked b ↔
    ¬(each 24 (shut (cells b)) ∧ 0 < (cells b 0).1 ∧ 0 < (cells b 0).2) := by
  rw [closing]
  change unlocked b ↔ ¬((closed b.1 ∧ closed b.2) ∧ 0 < b.1.count 25 ∧ 0 < b.2.count 25)
  rw [List.count_pos_iff,List.count_pos_iff]
  constructor
  · rintro h ⟨⟨u,v⟩,a,c⟩
    rcases h a c with ha|hc
    · exact (can_enter a).mp ha v
    · exact (can_enter (b := b.swap) c).mp hc u
  · intro h a c
    rw [can_enter a,can_enter (b := b.swap) c]
    by_cases e : closed b.2
    · exact .inr (fun t => h ⟨⟨t,e⟩,a,c⟩)
    exact .inl e

theorem tag_iff {n : ℕ} {b : Board} (h : shape n b) :
    tag b ∈ words n 24 (root n) ↔ live n b := by
  obtain ⟨x,y,u,v⟩ := h
  have mx := accounting front u
  have my := accounting back v
  rw [tag,put_iff (n := n) (s := root n) le_rfl le_rfl,fits]
  simp only [root,Bool.false_eq_true,false_and,not_false_eq_true,and_true]
  change (mass (histogram front b.1) 24 ≤ n ∧ mass (histogram back b.2) 24 ≤ n ∧
    (n < n ∨ 0 < mass (histogram front b.1) 24) ∧
    (n < n ∨ 0 < mass (histogram back b.2) 24) ∧
    each 24 (clear (cells b)) ∧ ¬(True ∧ each 24 (shut (cells b)) ∧
    0 < (cells b 0).1 ∧ 0 < (cells b 0).2)) ↔ _
  simp only [eq_self,true_and,← safe,mixing,positive_iff _ u,positive_iff _ v]
  simp only [Nat.lt_irrefl,false_or]
  constructor
  · rintro ⟨_,_,a,d,m,t⟩
    exact ⟨⟨x,y,u,v,m⟩,t,fun e => e.elim (fun z => z a) (fun z => z d)⟩
  · rintro ⟨z,t,k⟩
    exact ⟨by omega,by omega,Classical.byContradiction (fun e => k (.inl e)),
      Classical.byContradiction (fun e => k (.inr e)),z.2.2.2.2,t⟩

theorem prev_test (b : Board) : previous b ↔
    ¬(each 24 (missing (cells b)) ∧ 0 < (cells b 0).2) := by
  change previous b ↔ ¬(each 24 (missing (cells b)) ∧ 0 < b.2.count 25)
  rw [List.count_pos_iff]
  constructor
  · rintro h ⟨wrong,bar⟩
    obtain ⟨d,u,l,e⟩ := h bar
    have c := wrong d u (by omega)
    rw [missing,cell_point b u] at c
    have t : b.1.count d < 2 ∧ b.2.count (25-d) = 0 := c l
    exact e.elim (Nat.not_le_of_gt t.1) (List.not_mem_of_count_eq_zero t.2)
  · intro h bar
    by_contra no
    refine h ⟨?_,bar⟩
    intro d u _
    rw [missing,cell_point b u]
    intro l
    by_cases k : 2 ≤ b.1.count d
    · exact False.elim (no ⟨d,u,l,.inl k⟩)
    · exact ⟨Nat.lt_of_not_le k,List.count_eq_zero_of_not_mem (fun z => no ⟨d,u,l,.inr z⟩)⟩

theorem restricted {n : ℕ} {b : Board} (h : shape n b) :
    tag b ∈ words n 24 (recent n) ↔ live n b ∧ previous b := by
  rw [← tag_iff h,prev_test,tag,put_iff (n := n) (s := root n) le_rfl le_rfl,
    put_iff (n := n) (s := recent n) le_rfl le_rfl]
  simp only [fits,root,recent,Bool.false_eq_true,eq_self,true_and,false_and,
    not_false_eq_true,and_true,and_assoc]

#print axioms restricted
#print axioms tag_iff
end DoubleSix.Static
