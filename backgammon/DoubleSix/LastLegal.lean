import DoubleSix.LastPrefix
import DoubleSix.LastGraph

/-! Refinement of every positive-mass transition to an actual maximal
legal turn. Includes arbitrary off padding on each side. -/
namespace DoubleSix.Last
open Rules
def pad (n x : Nat) := x :: List.replicate n 0
def board (n : Nat) (s : Pair) : Board := (pad n s.1,pad n s.2)
def enemy (p q d : Nat) := if q=25-(p-d) then 25 else q

theorem single (n p q d : Nat) (hp : p ≤ 25) (lo : 1 ≤ d) (hi : d ≤ 6) (small : d < p) :
    Allows (board n (p,q)) d p ∧
    applyStep (board n (p,q)) d p = board n (p-d, enemy p q d) := by
  have nz : 25-(p-d) ≠ 0 := by omega
  have cnt : (pad n q).count (25-(p-d)) = if q=25-(p-d) then 1 else 0 := by
    have z : (List.replicate n 0).count (25-(p-d)) = 0 :=
      List.count_eq_zero_of_not_mem (by simp [List.mem_replicate,nz])
    simp [pad,List.count_cons,z]
  constructor
  · refine ⟨lo,hi,List.mem_cons_self,by omega,hp,?_,?_⟩
    · simp [board,pad,List.mem_replicate]
      omega
    · rw [if_pos small]
      change (pad n q).count _ ≤ _
      rw [cnt]
      split <;> decide
  · have h : blot (board n (p,q)) d p ↔ q=25-(p-d) := by
      unfold blot
      change d < p ∧ (pad n q).count _ = 1 ↔ _
      rw [cnt]
      simp [small]
    by_cases hit : q=25-(p-d)
    · rw [applyStep,if_pos (h.mpr hit)]
      subst q
      simp [board,pad,enemy]
    · rw [applyStep,if_neg (mt h.mp hit)]
      simp [hit,board,pad,enemy]

theorem realizes (n p q : Nat) (ds : List Nat) (hp : p ≤ 25)
    (dice : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6)
    (live : (finish p q ds).2 ≠ 0) :
    ∃ tr, Prefix (board n (p,q)) ds tr (board n (finish p q ds)).swap ∧
      tr.length = ds.length := by
  induction ds generalizing p q with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | cons d ds ih =>
    have h := dice d List.mem_cons_self
    by_cases a : d < p
    · simp only [finish,a,if_true] at live ⊢
      obtain ⟨tr,pre,len⟩ := ih (p-d) (enemy p q d) (by omega)
        (fun e m => dice e (List.mem_cons_of_mem _ m)) live
      obtain ⟨allowed,step⟩ := single n p q d hp h.1 h.2 a
      refine ⟨(d,p)::tr,.more allowed ?_,congrArg Nat.succ len⟩
      rw [step]
      exact pre
    · simp [finish,a] at live

theorem normal {s r : Pair} (n : Nat) (h : 0 < weight s)
    (dice : 1 ≤ r.1 ∧ r.1 ≤ 6 ∧ 1 ≤ r.2 ∧ r.2 ≤ 6)
    (ds : List Nat) (orderOk : ds ∈ orders r.1 r.2)
    (live : (finish s.1 s.2 ds).2 ≠ 0) :
    ∃ tr, (tr,(board n (finish s.1 s.2 ds)).swap) ∈ moves (board n s) r.1 r.2 := by
  have range : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6 := by
    by_cases e : r.1=r.2
    · simp [orders,e] at orderOk
      subst ds
      simp [dice.2.2]
    · simp [orders,e] at orderOk
      rcases orderOk with rfl|rfl <;> simp [dice.1,dice.2.1,dice.2.2]
  obtain ⟨tr,pre,len⟩ := realizes n s.1 s.2 ds (good h).2.1 range live
  exact ⟨tr,maximal orderOk pre len⟩

theorem policy {s r : Pair} (n : Nat) (h : 0 < weight s)
    (dice : 1 ≤ r.1 ∧ r.1 ≤ 6 ∧ 1 ≤ r.2 ∧ r.2 ≤ 6)
    (next : 0 < weight (selected s r)) :
    ∃ tr, (tr,(board n (selected s r)).swap) ∈ moves (board n s) r.1 r.2 := by
  have pos := Nat.ne_of_gt (good next).2.2.1
  unfold selected at pos ⊢
  split
  · rename_i one
    simp [one] at pos
  · rename_i other
    rw [if_neg other] at pos
    dsimp only
    split
    · rename_i ord
      exact normal (r:=r) n h dice _ (by
        by_cases e : r.1=r.2
        · simp [orders,order,e]
        · simp [orders,order,e,Ne.symm e]) (by simpa [ord] using pos)
    · rename_i ord
      exact normal (r:=r) n h dice _ (by
        by_cases e : r.1=r.2 <;> simp [orders,order,e]) (by simpa [ord] using pos)

theorem slow (p q : Nat) (h : 4 < p) :
    (finish p q [1,1,1,1]).2 = p-4 := by
  simp only [finish,if_pos (show 1 < p by omega),if_pos (show 1 < p-1 by omega),
    if_pos (show 1 < p-1-1 by omega),if_pos (show 1 < p-1-1-1 by omega)]
  omega

theorem reserve {s : Pair} (n : Nat) (h : 0 < weight s) :
    ∃ tr z, (tr,z) ∈ moves (board n s) 1 1 ∧ (∃ p ∈ z.1, 0 < p) ∧ ∃ q ∈ z.2, 0 < q := by
  have hp := (good h).1
  have len : (finish s.1 s.2 [1,1,1,1]).2 ≠ 0 := by rw [slow _ _ hp];omega
  obtain ⟨tr,ok⟩ := normal (r:=(1,1)) n h (by decide) [1,1,1,1] (by decide) len
  refine ⟨tr,_,ok,⟨_,List.mem_cons_self,Nat.pos_of_ne_zero len⟩,?_
    ⟩
  have opp := (good h).2.2.1
  simp only [board,Prod.fst_swap,Prod.snd_swap,pad,List.mem_cons,finish,if_pos (show 1 < s.1 by omega),
    if_pos (show 1 < s.1-1 by omega),if_pos (show 1 < s.1-1-1 by omega),
    if_pos (show 1 < s.1-1-1-1 by omega)]
  have aux (a b : Nat) (ha : 0 < a) : 0 < (if a=b then 25 else a) := by
    split
    · decide
    · exact ha
  exact ⟨_,Or.inl rfl,aux _ _ (aux _ _ (aux _ _ (aux _ _ opp)))⟩

#print axioms policy
#print axioms reserve
end DoubleSix.Last
