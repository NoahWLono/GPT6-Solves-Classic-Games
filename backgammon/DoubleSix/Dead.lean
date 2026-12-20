import DoubleSix.Post

/-! A live offer for player zero when her opponent can never redouble.
Use signed utilities in player zero's perspective. The terminal comparison
is explicit, so no monotonicity of a match-equity estimate is assumed. -/
namespace DoubleSix.Dead
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Transport
open DoubleSix.Bear (rolls sum_mono)
open Filter Topology Function

/-- Player one has borne off at least one checker. The first side of the
board is always the roller, even when the names of players are fixed. -/
def single (p : Bool) (b : Board) := if p then 0 ∈ b.1 else 0 ∈ b.2

theorem step {p : Bool} {b : Board} (h : single p b) {d i : ℕ} (a : Allows b d i) :
    single p (applyStep b d i) := by
  obtain ⟨hd,_,_,hi,lim,_,_⟩ := a
  have np : 0 ≠ i := by omega
  have nq : 0 ≠ 25-(i-d) := by omega
  cases p
  · change 0 ∈ b.2 at h
    change 0 ∈ (applyStep b d i).2
    simp only [applyStep]
    split
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne nq).mpr h)
    · exact h
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne np).mpr h)

theorem trace {p : Bool} {b z : Board} {ds tr} (h : single p b) (m : Prefix b ds tr z) :
    single p z := by
  induction m with
  | nil => exact h
  | more a _ ih => exact ih (step h a)

theorem turn {p : Bool} {b : Board} {r : Result} {d e : ℕ} (h : single p b)
    (m : r ∈ moves b d e) : single p r.2 ∧ single (!p) r.2.swap := by
  obtain ⟨_,_,a⟩ := ((moves_iff _ _ _ _).mp m).1
  have w := trace h a
  exact ⟨w,by cases p <;> exact w⟩

variable {C : Type} {r : Terms C} {c d : C}

structure DeadCube (r : Terms C) (c d : C) : Prop where
  current : r.canOffer false c = true
  closed : r.canOffer true c = false
  price : r.accepted false c = d
  dead : ∀ p, r.canOffer p d = false
  improves : ∀ p l, r.win p c l ≤ r.win p d l

structure Cash (r : Terms C) (c : C) : Prop where
  win : ∀ l, 0 ∈ l → r.win false c l ≤ r.pass false c
  loss : ∀ l, r.win true c l ≤ r.pass false c

variable (h : DeadCube r c d) (g : Cash r c)

/-- A bound local to one turn suffices because a hit preserves all off men. -/
theorem cash_roll (x : State C → ℝ) (b : Position) (p : Bool) (w : single p b.val)
    (cash : Cash r c) (tail : ∀ q : Position, single (!p) q.val → x (q,!p,c) ≤ r.pass false c) :
    roll r x b p c ≤ r.pass false c := by
  let s : State C := (b,p,c)
  let f (z : Roll) := fold (pay _ x) (choices r s c z)
  let k := r.pass false c
  have each (z : Roll) : f z ≤ k := by
    obtain ⟨a,eq⟩ := (all_actions r s c z (pay _ x)).1
    have q := turn w a.property
    refine eq.le.trans ?_
    by_cases e : finished a.val.2.swap
    · simp only [next,e,dif_pos,pay,Sum.elim_inl,id]
      change r.win p c a.val.2.2 ≤ _
      have win : ∀ t z, single t z → r.win t c z.2 ≤ k := by
        intro t z sz
        cases t
        · exact cash.win z.2 sz
        · exact cash.loss z.2
      exact win _ _ q.1
    · simp only [next,dif_neg e,pay,Sum.elim_inr]
      exact tail _ q.2
  have count (l : List Roll) :
      (l.map (fun _ => k)).sum = (l.length:ℝ) * k := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  have cap := sum_mono rolls f (fun _ => k) (fun z _ => each z)
  rw [count,Bear.mass.1] at cap
  change (rolls.map f).sum / 36 ≤ k
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 36)).mpr
  push_cast at cap
  exact cap.trans_eq (mul_comm _ _)

noncomputable def op (r : Terms C) := T _ (game r)
include h

theorem at_paid (x : State C → ℝ) (b : Position) (p : Bool) :
    op r x (b,p,d) = roll r x b p d := by
  rw [op,formula,h.dead]; rfl

theorem at_live (x : State C → ℝ) (b : Position) :
    op r x (b,false,c) = max (roll r x b false c) (min (r.pass false c) (op r x (b,false,d))) := by
  rw [at_paid h,op,formula,h.current,h.price]
  rfl

theorem at_closed (x : State C → ℝ) (b : Position) :
    op r x (b,true,c) = roll r x b true c := by
  rw [op,formula,h.closed]; rfl

theorem compare_roll (x : State C → ℝ) (b : Position) (p : Bool)
    (tail : ∀ q : Position, x (q,!p,c) ≤ x (q,!p,d)) :
    roll r x b p c ≤ roll r x b p d := by
  let s : State C := (b,p,c)
  let t : State C := (b,p,d)
  unfold roll post
  simp only [Sum.elim_inr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro z _
  refine le_trans ?_ (one_mul _).le
  apply tree_le p _ _ (next r s c z) (next r t d z) (by norm_num : (0:ℝ) ≤ 1)
  intro m
  by_cases e : finished m.val.2.swap
  · simp only [next,e,dif_pos,pay,Sum.elim_inl,id,one_mul]
    exact h.improves _ _
  · simp only [next,dif_neg e,pay,Sum.elim_inr,one_mul]
    exact tail _

variable [Fintype C]

theorem upper (b : Position) (p : Bool) :
    value _ (game r) (b,p,c) ≤ value _ (game r) (b,p,d) := by
  have inv (n : ℕ) (a : Position) (t : Bool) :
      (op r)^[n] 0 (a,t,c) ≤ (op r)^[n] 0 (a,t,d) := by
    induction n generalizing a t with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply',at_paid h]
      have w := compare_roll h ((op r)^[n] 0) a t (fun q => ih q (!t))
      cases t
      · rw [at_live h,at_paid h]
        exact max_le w (min_le_right _ _)
      · rw [at_closed h]
        exact w
  have lim := Stochastic.block_converges (contraction _ (game r)) 0
  refine le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp lim (b,p,c))
    (tendsto_pi_nhds.mp lim (b,p,d)) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← iterate_mul]
  exact inv _ b p

theorem floor (b : Position) :
    min (r.pass false c) (value _ (game r) (b,false,d)) ≤ value _ (game r) (b,false,c) := by
  have eq : op r (value _ (game r)) = value _ (game r) := equation _ _
  have w := at_live h (value _ (game r)) b
  rw [eq] at w
  exact (le_max_right _ _).trans w.ge

theorem give (b : Position) (taken : value _ (game r) (b,false,d) ≤ r.pass false c) :
    value _ (game r) (b,false,c) = value _ (game r) (b,false,d) := by
  have w := floor h b
  rw [min_eq_right taken] at w
  exact le_antisymm (upper h b false) w

include g

theorem capped (b : Position) (p : Bool) (w : single p b.val) :
    value _ (game r) (b,p,c) ≤ r.pass false c := by
  let k := r.pass false c
  let z : State C → ℝ := fun _ => k
  have inv (n : ℕ) (a : Position) (t : Bool) (s : single t a.val) :
      (op r)^[n] z (a,t,c) ≤ k := by
    induction n generalizing a t with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      have v := cash_roll ((op r)^[n] z) a t s g (fun q => ih q (!t))
      cases t
      · rw [at_live h]
        exact max_le v (min_le_left _ _)
      · rw [at_closed h]
        exact v
  have lim := Stochastic.block_converges (contraction _ (game r)) z
  apply le_of_tendsto (tendsto_pi_nhds.mp lim (b,p,c))
  refine Eventually.of_forall fun n => ?_
  rw [← iterate_mul]
  exact inv _ b p w

theorem give_after_off (b : Position) (w : 0 ∈ b.val.2) :
    value _ (game r) (b,false,c) = min (r.pass false c) (value _ (game r) (b,false,d)) :=
  le_antisymm (le_min (capped h g b false w) (upper h b false)) (floor h b)

#print axioms upper
#print axioms give
#print axioms give_after_off
end DoubleSix.Dead
