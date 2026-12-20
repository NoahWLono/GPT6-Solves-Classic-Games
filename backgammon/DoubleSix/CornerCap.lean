import DoubleSix.CornerResult
import DoubleSix.CashMap

/-! Cap by the number of further accepted doubles. The state counter
decrements only on a take and the offerer rolls immediately. -/
namespace DoubleSix.Reduced.Corner.Cap
open DoubleSix.Cash
open Place
noncomputable section
abbrev State := Key × ℕ

def play (k : ℕ) (s : Place) (p b : Bool) :=
  Shape.project (fun key => (key,k)) (roll s p b)

def game : Game State
| (x,0) => play 0 x.1 x.2.1 x.2.2
| (x,k+1) => if x.2.2 then .fork x.2.1 (play (k+1) x.1 x.2.1 true)
    (.fork (!x.2.1) (.pay (signed x.2.1 1)) (.raise (play k x.1 x.2.1 false))) else play (k+1) x.1 x.2.1 false

theorem plain_play (s : Place) (p b : Bool) (k : ℕ) : plain (play k s p b) := by
  have aux (t : Cash.Tree Key) (h : plain t) :
      plain (Shape.project (fun z => (z,k)) t) := by
    induction t with
    | pay _ | next _ | raise _ => exact h
    | fork _ _ _ x y | toss _ _ _ x y => exact ⟨x h.1,y h.2⟩
  exact aux _ (is_plain s p b)

theorem stop (s : Place) (p b : Bool) (k : ℕ) :
    risk (fun _ => 1) (play k s p b) ≤ 3/4 := by
  rw [play,risk,Shape.charge]
  exact ends _ _ _

theorem rules : Rules game := by
  constructor
  · rintro ⟨⟨s,p,b⟩,_|k⟩
    · exact (plain_ok _ (plain_play _ _ _ _)).1
    cases b
    · exact (plain_ok _ (plain_play _ _ _ _)).1
    exact ⟨(plain_ok _ (plain_play _ _ _ _)).1,by simp [valid,abs_signed],
      (plain_ok _ (plain_play _ _ _ _)).1⟩
  · rintro i ⟨⟨s,p,b⟩,_|k⟩
    · exact (plain_ok _ (plain_play _ _ _ _)).2.1 i
    cases b
    · exact (plain_ok _ (plain_play _ _ _ _)).2.1 i
    exact ⟨(plain_ok _ (plain_play _ _ _ _)).2.1 i,fun ne =>
      ⟨trivial,fun h => (by cases p <;> cases i <;> simp_all)⟩⟩
  · intro B hb
    have u (k s p b) := ((plain_ok _ (plain_play s p b k)).2.2 B hb).trans
      (show B ≤ 2*B from by linarith)
    rintro ⟨⟨s,p,b⟩,_|k⟩
    · exact u 0 s p b
    cases b
    · exact u (k+1) s p false
    change max (cash _ _) (max |signed p 1| (2 * cash _ _)) ≤ 2*B
    rw [abs_signed,abs_one]
    exact max_le (u _ _ _ _) (max_le (by linarith) (mul_le_mul_of_nonneg_left
      ((plain_ok _ (plain_play _ _ _ _)).2.2 B hb) (by norm_num)))
  refine ⟨1,3/4,by norm_num,?_⟩
  rintro ⟨⟨s,p,b⟩,_|k⟩
  · exact stop s p b 0
  cases b
  · exact stop s p false (k+1)
  change max (risk _ (play (k+1) s p true)) (max 0 (1*risk _ (play k s p false))) ≤ 3/4
  rw [one_mul]
  exact max_le (stop s p true _) (max_le (by norm_num) (stop s p false k))

def bound (s : State) : ℝ := 3*2^s.2
theorem escrow (x : State) : cash bound (game x) ≤ bound x := by
  have u (k s p b) : cash bound (play k s p b) ≤ 3*2^k := by
    rw [cash,play,Shape.charge]
    have e : (3:ℝ) ≤ 3*2^k := by
      apply le_mul_of_one_le_right (by norm_num)
      exact one_le_pow₀ (by norm_num)
    exact (plain_ok _ (is_plain s p b)).2.2 _ e
  rcases x with ⟨⟨s,p,b⟩,_|k⟩
  · exact u 0 s p b
  cases b
  · exact u (k+1) s p false
  change max (cash _ _) (max |signed p 1| (2*cash _ _)) ≤ (3:ℝ)*2^(k+1)
  rw [abs_signed,abs_one]
  refine max_le (u _ _ _ _) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  rw [pow_succ]
  linarith only [u k s p false]

theorem safe {X : Type} (i : Bool) (σ : Actor State X) (s : State) (c : X) :
    Safe game i σ s c := by
  intro Y τ d
  have pos : 0 ≤ (flat bound : Price State X Y) := fun t _ _ => by
    change 0 ≤ bound t
    unfold bound
    positivity
  exact integrable_of_charge pos (fun t u v =>
    (one_worst i σ τ (by norm_num) abs bound le_rfl (game t) u v).trans (escrow t)) s c d

#print axioms rules
#print axioms safe
end
end DoubleSix.Reduced.Corner.Cap
