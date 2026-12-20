import DoubleSix.ReducedPlay

namespace DoubleSix.Reduced
open Filter Topology

variable {h n : Nat} {t : Data} {s : Bool} {b : Board} {p : Option Bool} {x u k : ℝ}
  (cert : certificate h t)

noncomputable def code (h : Nat) (t : Data) (s : Bool) (b : Board) : ℝ := child h t s b
noncomputable def neutral (t : Data) (s : Bool) : ℝ := 3*(t.scale s:ℝ)

def choose (h : Nat) (t : Data) (s : Bool) (b : Board) (d : Roll) : Board :=
  ((endpoints h b d).filter fun z => child h t s z == best h t s b d).headD b

include cert in
theorem choice (s : Bool) (v : legal h b) {r : Roll} (hr : r ∈ rolls) :
    Turn h b r (choose h t s b r) ∧ child h t s (choose h t s b r) = best h t s b r := by
  obtain ⟨z,m,eq,_⟩ := optimum cert v s hr
  let L := (endpoints h b r).filter fun y => child h t s y == best h t s b r
  have mem : z ∈ L := List.mem_filter.mpr ⟨(endpoints_iff _ _ _ _).mpr m,by simp [eq]⟩
  have good : L.headD b ∈ L := by
    cases eql : L with
    | nil => rw [eql] at mem; contradiction
    | cons => exact List.mem_cons_self
  exact ⟨(endpoints_iff _ _ _ _).mp (List.mem_filter.mp good).1,
    eq_of_beq (List.mem_filter.mp good).2⟩

include cert in
theorem roll_eq (s : Bool) (live : legal h b) :
    6*(t.scale s:ℝ)-avg (fun r => (best h t s b r:ℝ)) = code h t s b := by
  have w := congrArg (fun m : Nat => (m:ℝ)) (value_row cert live s).2
  rw [mean_nat,code,child,if_neg (not_end live)]
  push_cast at w ⊢
  linarith

theorem affine_avg (f d : Roll → ℝ) (q : ℝ) :
    avg (fun r => f r + q*d r) = avg f + q*avg d := by unfold avg; ring

include cert in
theorem protect (g : Run h t s p n b x u k) :
    (p = some true → code h t s b ≤ x + neutral t s*u) ∧
    (p = some false → x ≤ code h t s b + neutral t s*u) := by
  induction g with
  | endGame p n b e => simp [code]
  | cutoff p b v =>
    have w : (t.value s b:ℝ) ≤ 6*(t.scale s:ℝ) := by
      exact_mod_cast (value_row cert v s).1
    rw [code,child,if_neg (not_end v),neutral]
    constructor <;> intro _ <;> linarith [Nat.cast_nonneg (α:=ℝ) (t.value s b)]
  | @move n b p v a f d k ok _ ih =>
    let bestR (r : Roll) : ℝ := best h t s b r
    have eq : 6*(t.scale s:ℝ)-avg bestR = code h t s b := roll_eq cert s v
    constructor
    · intro hp
      have cmp := mean_le f (fun r => bestR r + neutral t s*d r) (by
        intro r hr
        have yes := (ih r hr).2 (by simp [hp,flip])
        rw [code,(ok r hr).2 hp] at yes
        exact yes)
      rw [affine_avg] at cmp
      linarith
    · intro hp
      have cmp := mean_le bestR (fun r => f r + neutral t s*d r) (by
        intro r hr
        apply le_trans _ ((ih r hr).1 (by simp [hp,flip]))
        exact Nat.cast_le.mpr (smallest (List.mem_map.mpr
          ⟨_,(endpoints_iff _ _ _ _).mpr (ok r hr).1,rfl⟩) _))
      rw [affine_avg] at cmp
      linarith
  | mix q lo hi _ _ l r =>
    constructor
    · intro p
      linarith [mul_le_mul_of_nonneg_left (l.1 p) lo,
        mul_le_mul_of_nonneg_left (r.1 p) (sub_nonneg.mpr hi)]
    · intro p
      linarith [mul_le_mul_of_nonneg_left (l.2 p) lo,
        mul_le_mul_of_nonneg_left (r.2 p) (sub_nonneg.mpr hi)]

include cert in
theorem optimal_tree (s : Bool) (n : Nat) (b : Board) (ok : terminal b ∨ legal h b) :
    ∃ x u k, ∀ p, Run h t s p n b x u k := by
  induction n generalizing b with
  | zero =>
    rcases ok with e|v
    · exact ⟨_,_,_,fun p => .endGame p _ _ e⟩
    · exact ⟨_,_,_,fun p => .cutoff p _ v⟩
  | succ n ih =>
    rcases ok with e|v
    · exact ⟨_,_,_,fun p => .endGame p _ _ e⟩
    let a := choose h t s b
    have sub (r : Roll) : ∃ y d g, r ∈ rolls → ∀ p, Run h t s p n (a r) y d g := by
      by_cases hr : r ∈ rolls
      · have m := (endpoints_iff _ _ _ _).mpr (choice cert s v hr).1
        obtain ⟨y,d,g,hg⟩ := ih _ (((checked cert v).1 _ hr).2 _ m)
        exact ⟨y,d,g,fun _ => hg⟩
      · exact ⟨0,0,0,fun z => (hr z).elim⟩
    choose f d g go using sub
    exact ⟨_,_,_,fun p => .move v a f d g
      (fun r hr => ⟨(choice cert s v hr).1,fun _ => (choice cert s v hr).2⟩)
      (fun r hr => go r hr (flip p))⟩

def Limit (h : Nat) (t : Data) (s : Bool) (p : Option Bool) (b : Board) (z : ℝ) :=
  ∃ f d k : Nat → ℝ, (∀ n, Run h t s p n b (f n) (d n) (k n)) ∧ Tendsto f atTop (𝓝 z)

include cert in
theorem saddle (s : Bool) (v : legal h b) :
    (∀ z, Limit h t s (some true) b z → code h t s b ≤ z) ∧
    (∀ z, Limit h t s (some false) b z → z ≤ code h t s b) ∧
    ∃ f d k : Nat → ℝ, (∀ p n, Run h t s p n b (f n) (d n) (k n)) ∧
      Tendsto f atTop (𝓝 (code h t s b)) := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨f,d,k,tree,c⟩
    have lim := c.add ((almost_sure cert _ _ _ tree).const_mul (neutral t s))
    rw [mul_zero,add_zero] at lim
    exact ge_of_tendsto lim (Eventually.of_forall fun n => (protect cert (tree n)).1 rfl)
  · rintro z ⟨f,d,k,tree,c⟩
    have lim := ((almost_sure cert _ _ _ tree).const_mul (neutral t s)).const_add (code h t s b)
    rw [mul_zero,add_zero] at lim
    exact le_of_tendsto_of_tendsto c lim
      (Eventually.of_forall fun n => (protect cert (tree n)).2 rfl)
  · choose f d k tree using fun n => optimal_tree cert s n b (.inr v)
    refine ⟨f,d,k,fun p n => tree n p,?_⟩
    have lim := (almost_sure cert _ _ _ (fun n => tree n none)).const_mul (neutral t s)
    rw [mul_zero] at lim
    have low := (tendsto_const_nhds (x:=code h t s b)).sub lim
    have high := lim.const_add (code h t s b)
    rw [sub_zero] at low
    rw [add_zero] at high
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low high
      (fun n => sub_le_iff_le_add.mpr ((protect cert (tree n (some true))).1 rfl))
      (fun n => (protect cert (tree n (some false))).2 rfl)

#print axioms choice
#print axioms saddle
end DoubleSix.Reduced
