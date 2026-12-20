import DoubleSix.LoneCore
import DoubleSix.LastLegal

/-! A single moving checker can always use the next die until it
finishes. The resulting full trace dominates every prefix of this
order, including the terminal prefix when some dice are unused. -/
namespace DoubleSix.Lone
open DoubleSix.Rules
open DoubleSix.Last (board pad)

def pack (n : Nat) (u : Route) : Result := (u.path,board n (u.x,u.y))
def faces (ds : List Nat) := ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6

variable {n x y d e p : Nat} {ds : List Nat}

theorem only (ok : Allows (board n (x,y)) d p) : p=x ∧ 0<x := by
  have h := ok.2.2.1
  have pos := ok.2.2.2.1
  simp only [board,pad,List.mem_cons,List.mem_replicate] at h
  omega

theorem step (n y : Nat) (xp : 0 < x) (up : x ≤ 25) (lo : 1 ≤ d) (hi : d ≤ 6) :
    Allows (board n (x,y)) d x ∧
    applyStep (board n (x,y)) d x = board n (x-d,hit x y d) := by
  by_cases live : d < x
  · have eq : hit x y d = Last.enemy x y d := by
      unfold hit Last.enemy
      split <;> split <;> omega
    rw [eq]
    exact Last.single n x y d up lo hi live
  constructor
  · refine ⟨lo,hi,List.mem_cons_self,xp,up,?_,?_⟩
    · intro b
      simp only [board,pad,List.mem_cons,List.mem_replicate] at b
      omega
    rw [if_neg live]
    refine ⟨?_,Or.inr ?_⟩ <;> intro r m <;>
      simp only [board,pad,List.mem_cons,List.mem_replicate] at m <;> omega
  simp [board,pad,applyStep,blot,live,hit]

def Covers (b : Board) (ds : List Nat) (r : Result) : Prop :=
  Prefix b ds r.1 r.2 ∧
  ∀ tr z, Prefix b ds tr z →
    tr.length ≤ r.1.length ∧ (tr.length = r.1.length → (tr,z)=r)

theorem covers (n y : Nat) (up : x ≤ 25) (dice : faces ds) :
    Covers (board n (x,y)) ds (pack n (play x y ds)) := by
  induction ds generalizing x y with
  | nil =>
    refine ⟨.nil _ _,?_⟩
    intro tr z h
    cases h
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons d ds ih =>
    by_cases endGame : x=0
    · rw [play,if_pos endGame]
      refine ⟨.nil _ _,?_⟩
      intro tr z h
      cases h with
      | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
      | more a _ => exact False.elim (Nat.ne_of_gt (only a).2 endGame)
    have bounds := dice d List.mem_cons_self
    obtain ⟨allow,eq⟩ := step n y (Nat.pos_of_ne_zero endGame) up bounds.1 bounds.2
    have tail := ih (hit x y d) (show x-d ≤ 25 by omega)
      (fun i m => dice i (List.mem_cons_of_mem _ m))
    rw [play,if_neg endGame]
    refine ⟨.more allow ?_,?_⟩
    · rw [eq]
      exact tail.1
    intro tr z h
    cases h with
    | nil => exact ⟨Nat.zero_le _,by intro g; cases g⟩
    | @more _ _ p _ path _ a r =>
      have hp := (only a).1
      subst p
      rw [eq] at r
      obtain ⟨short,same⟩ := tail.2 _ _ r
      refine ⟨Nat.succ_le_succ short,?_⟩
      intro len
      have b := same (Nat.succ.inj len)
      exact congrArg (fun w : Result => ((d,x)::w.1,w.2)) b

theorem Covers.best {b : Board} {r : Result} {tr z} (h : Covers b ds r)
    (pfx : Prefix b ds tr z) : noWorse r.1 tr := by
  obtain ⟨short,same⟩ := h.2 _ _ pfx
  refine ⟨short,?_⟩
  intro a c
  rw [← congrArg Prod.fst (same (c.trans a.symm))]
  exact Nat.le_refl _

theorem trans {t u v : Path} (a : noWorse t u) (b : noWorse u v) : noWorse t v := by
  unfold noWorse at *
  obtain ⟨x,y⟩ := a
  obtain ⟨p,q⟩ := b
  exact ⟨Nat.le_trans p x,fun l m => Nat.le_trans (q (by omega) m) (y l (by omega))⟩

#print axioms covers
end DoubleSix.Lone
