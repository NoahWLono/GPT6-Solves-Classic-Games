import DoubleSix.Saddle

/-!
Each finite play tree can choose new selectors at each history, and mix
finite trees with arbitrary real probabilities. At the cutoff we record
only the reward already paid and the probability of surviving. Values
below are in fixed-player coordinates.
-/
namespace DoubleSix.Arena
open DoubleSix.Rules
open DoubleSix.Bear (rolls sum_mono)
open Filter Topology

variable {S : Type} (G : Layout S) (g : Game G)

abbrev Resolved (s : S) := ℝ ⊕ ((r : Roll) → Leaf G s r)

def resolve (p q : Policy G) (s : S) : Resolved G s :=
  let a := pick (p.pre s) (q.pre s) (g s)
  a.elim Sum.inl fun turns => Sum.inr fun r =>
    pick (p.postRoll s a r) (q.postRoll s a r) (turns r)

noncomputable def mean (f : Roll → ℝ) := (rolls.map f).sum / 36

noncomputable def expect (v : S → ℝ) {s : S} (h : Resolved G s) : ℝ :=
  h.elim id fun a => mean (fun r => pay G v (a r))

theorem resolved_game (v : S → ℝ) (p q : Policy G) (s : S) :
    T G (pairGame G g p q) v s = expect G v (resolve G g p q s) := by
  unfold T pairGame resolve
  rw [fold]
  cases pick (p.pre s) (q.pre s) (g s) <;> rfl

variable (allow : Policy G → Policy G → Prop)

inductive Run : ℕ → S → ℝ → ℝ → Prop
| cutoff (s : S) : Run 0 s 0 1
| pass {n s z p q} (ok : allow p q) (h : resolve G g p q s = .inl z) : Run (n+1) s z 0
| play {n s p q} (ok : allow p q) (a : (r : Roll) → Leaf G s r)
    (h : resolve G g p q s = .inr a) (f d : Roll → ℝ)
    (over : ∀ r ∈ rolls, ∀ z, (a r).target = .inl z → f r=z ∧ d r=0)
    (later : ∀ r ∈ rolls, ∀ t, (a r).target = .inr t → Run n t (f r) (d r)) :
    Run (n+1) s (mean f) (mean d)
| mix {n s x y d e} (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (u : Run n s x d) (v : Run n s y e) : Run n s (w*x+(1-w)*y) (w*d+(1-w)*e)

theorem run_survival {n s x d} (a : Run G g allow n s x d) :
    Survival n (G.board s) d := by
  induction a with
  | cutoff s => exact .cutoff (G.live s)
  | pass => exact .out _ _
  | @play n s p q ok a h f d over _ ih =>
    refine .turn (G.live s) d (fun r => (a r).play) (fun r => (a r).legal) ?_
    intro r hr
    cases eq : (a r).target with
    | inl z => rw [(over r hr z eq).2]; exact .out _ _
    | inr t =>
      rw [← (a r).follows t eq]
      exact ih r hr t eq
  | mix w lo hi _ _ ih jh => exact .mix w lo hi ih jh

theorem affine_average (a M : ℝ) (u f d : Roll → ℝ)
    (h : ∀ r ∈ rolls, a * u r ≤ a * f r + M * d r) :
    a * mean u ≤ a * mean f + M * mean d := by
  have step (l : List Roll) (hl : ∀ r ∈ l, a * u r ≤ a * f r + M * d r) :
      a * (l.map u).sum ≤ a * (l.map f).sum + M * (l.map d).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      have tail := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith [hl b List.mem_cons_self]
  unfold mean
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (step _ h) (by norm_num)

theorem security {a M : ℝ} {v : S → ℝ}
    (endBound : ∀ s, a * v s ≤ M)
    (localBound : ∀ p q, allow p q → ∀ s, a * v s ≤ a * T G (pairGame G g p q) v s)
    {n s x d} (tree : Run G g allow n s x d) :
    a * v s ≤ a * x + M * d := by
  induction tree with
  | cutoff s => simpa using endBound s
  | @pass n s z p q ok h =>
    have b := localBound p q ok s
    rw [resolved_game, h] at b
    simpa [expect] using b
  | @play n s p q ok act h f d over _ ih =>
    have b := localBound p q ok s
    rw [resolved_game, h] at b
    refine b.trans (affine_average a M (fun r => pay G v (act r)) f d ?_)
    intro r hr
    change a * ((act r).target.elim id v) ≤ _
    cases eq : (act r).target with
    | inl z => simp only [(over r hr z eq).1,(over r hr z eq).2,Sum.elim_inl,id,mul_zero,add_zero,le_refl]
    | inr t => exact ih r hr t eq
  | mix w lo hi _ _ ih jh =>
    linarith [mul_le_mul_of_nonneg_left ih lo, mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr hi)]

variable [Fintype S]

/-- Arbitrary deviations at each history. It is not required that the
different horizons use consistent choices. -/
def LimitReward (s : S) (y : ℝ) : Prop :=
  ∃ f d : ℕ → ℝ, (∀ k, Run G g allow (2651*k) s (f k) (d k)) ∧ Tendsto f atTop (𝓝 y)

theorem security_limit {a : ℝ} {v : S → ℝ}
    (localBound : ∀ p q, allow p q → ∀ s, a * v s ≤ a * T G (pairGame G g p q) v s)
    {s y} (lim : LimitReward G g allow s y) : a * v s ≤ a * y := by
  let M := dist (fun s => a * v s) (fun _ => (0:ℝ))
  have upper (t : S) : a * v t ≤ M := by
    have le := dist_le_pi_dist (fun s => a * v s) (fun _ => (0:ℝ)) t
    rw [Real.dist_eq,sub_zero] at le
    exact (le_abs_self _).trans le
  obtain ⟨f,d,h,conv⟩ := lim
  have van := almost_sure (G.valid s) (G.unlocked s) d fun k => run_survival G g allow (h k)
  have aux := (conv.const_mul a).add (van.const_mul M)
  rw [mul_zero,add_zero] at aux
  exact ge_of_tendsto aux (Eventually.of_forall fun k => security G g allow upper localBound (h k))

theorem high_step (p q : Policy G) (hp : p = optimal G (value G g) true) (s : S) :
    value G g s ≤ T G (pairGame G g p q) (value G g) s := by
  subst p
  calc
    value G g s = T G g (value G g) s := congrFun (equation G g).symm s
    _ ≤ _ := (pick_high (post G (value G g)) (q.pre s) (g s)).trans
        (post_high G (value G g) q s _)

theorem low_step (p q : Policy G) (hq : q = optimal G (value G g) false) (s : S) :
    T G (pairGame G g p q) (value G g) s ≤ value G g s := by
  subst q
  calc
    _ ≤ T G g (value G g) s := (post_low G (value G g) p s _).trans
        (pick_low (post G (value G g)) (p.pre s) (g s))
    _ = _ := congrFun (equation G g) s

/-- Against either fixed greedy player no limit of finite-horizon mixed
history-dependent deviations can improve on the value. -/
theorem history_saddle :
    ∃ p q : Policy G, ∀ s y,
      (LimitReward G g (fun _ b => b=q) s y → y ≤ value G g s) ∧
      (LimitReward G g (fun b _ => b=p) s y → value G g s ≤ y) := by
  refine ⟨optimal G (value G g) true,optimal G (value G g) false,fun s y => ⟨?_,?_⟩⟩
  · intro h
    have z := security_limit G g _ (a:=-1) (v:=value G g)
      (fun p q e t => by simpa using low_step G g p q e t) h
    linarith
  · intro h
    have z := security_limit G g _ (a:=1) (v:=value G g)
      (fun p q e t => by simpa using high_step G g p q e t) h
    simpa using z

#print axioms security
#print axioms history_saddle

open Function
omit [Fintype S] in
theorem positional_run {p q : Policy G} (ok : allow p q) (n : ℕ) (s : S) :
    ∃ d, Run G g allow n s ((T G (pairGame G g p q))^[n] 0 s) d := by
  induction n generalizing s with
  | zero => exact ⟨1,.cutoff _⟩
  | succ n ih =>
    rw [iterate_succ_apply',resolved_game]
    cases eq : resolve G g p q s with
    | inl z => exact ⟨0,.pass ok eq⟩
    | inr acts =>
      let u := (T G (pairGame G g p q))^[n] 0
      let f := fun r => pay G u (acts r)
      let d := fun r => (acts r).target.elim (fun _ => (0:ℝ))
        (fun t => Classical.choose (ih t))
      refine ⟨mean d,.play ok acts eq f d ?_ ?_⟩
      · intro r _ z hz
        simp [f,d,pay,hz]
      · intro r _ t ht
        simpa only [f,d,pay,ht,Sum.elim_inr] using (Classical.choose_spec (ih t) :
          Run G g allow n t (u t) (Classical.choose (ih t)))

theorem positional_limit {p q : Policy G} (ok : allow p q) (s : S) :
    LimitReward G g allow s (value G (pairGame G g p q) s) := by
  let f := fun k => (T G (pairGame G g p q))^[2651*k] 0 s
  have h (k : ℕ) : ∃ d, Run G g allow (2651*k) s (f k) d :=
    positional_run G g allow ok _ s
  refine ⟨f, fun k => Classical.choose (h k), fun k => Classical.choose_spec (h k),?_⟩
  have c := Stochastic.block_converges (contraction G (pairGame G g p q)) 0
  simpa only [f,iterate_mul,value] using (tendsto_pi_nhds.mp c s)

theorem greedy_reward (s : S) :
    let p := optimal G (value G g) true
    let q := optimal G (value G g) false
    LimitReward G g (fun a b => a=p ∧ b=q) s (value G g s) := by
  intro p q
  have eq : T G (pairGame G g p q) (value G g) = value G g :=
    funext fun t => le_antisymm (low_step G g p q rfl t) (high_step G g p q rfl t)
  have same := (unique G (pairGame G g p q)).unique eq (equation G _)
  have h := positional_limit G g (fun a b => a=p ∧ b=q) (p:=p) (q:=q) ⟨rfl,rfl⟩ s
  rw [← same] at h
  exact h

#print axioms greedy_reward
end DoubleSix.Arena
