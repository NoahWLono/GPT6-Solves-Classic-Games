import DoubleSix.CashCapSpeed

/-! Before the first take the stake is constant. Supply an arbitrary
signed table for the value following acceptance (in the new units).
The resulting game is a uniformly stopping bounded arena. -/
namespace DoubleSix.Center
open Arena Full Transport
open DoubleSix.Bear (rolls)
noncomputable section
abbrev State := Full.State Unit
abbrev Table := State → ℝ

def terms (j : Bool) : Terms Unit where
  canOffer _ _ := false
  accepted _ _ := ()
  pass _ _ := 0
  win p _ l := (Full.money 0 j).win p none l

def wait (j : Bool) (x : Table) (s : State) :=
  roll (terms j) x s.1 s.2.1 ()

def quote (p : Bool) (v y : ℝ) :=
  if p then min v (max (-1) (2*y)) else max v (min 1 (2*y))

def before (j : Bool) (y : Table) : Arena.Game (layout Unit) := fun s =>
  let p := s.2.1
  let toss := Choice.leaf (Sum.inr (choices (terms j) s ()))
  let take := Choice.leaf (Sum.inl (2*y s))
  if p then .low toss (.high (.leaf (.inl (-1))) take)
  else .high toss (.low (.leaf (.inl 1)) take)

def price (j : Bool) (y : Table) := value _ (before j y)

theorem eval (j : Bool) (y x : Table) (s : State) :
    T _ (before j y) x s = quote s.2.1 (wait j x s) (y s) := by
  rcases s with ⟨b,_|_,⟨⟩⟩ <;> rfl

theorem fixes (j : Bool) (y : Table) (s : State) :
    quote s.2.1 (wait j (price j y) s) (y s) = price j y s :=
  (eval _ _ _ _).symm.trans (congrFun (equation _ (before j y)) s)

theorem quote_gap (p : Bool) (a b c d : ℝ) :
    |quote p a c - quote p b d| ≤ max |a-b| (2*|c-d|) := by
  have e : |2*c-2*d| = 2*|c-d| := by rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have z : 0 ≤ 2*|c-d| := by positivity
  cases p
  · apply (abs_max_sub_max_le_max _ _ _ _).trans
    exact max_le_max le_rfl ((abs_min_sub_min_le_max _ _ _ _).trans
      (by rw [sub_self,abs_zero,e,max_eq_right z]))
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le_max le_rfl ((abs_max_sub_max_le_max _ _ _ _).trans
    (by rw [sub_self,abs_zero,e,max_eq_right z]))

theorem wait_gap (j : Bool) {x z : Table} {e : ℝ} (p : 0 ≤ e)
    (h : ∀ s, |x s-z s| ≤ e) (s : State) :
    |wait j x s-wait j z s| ≤ e := by
  let t : State := (s.1,s.2.1,())
  let f (y : Table) (r) := fold (pay _ y) (choices (terms j) t () r)
  have le (r) (_ : r ∈ rolls) : |f x r-f z r| ≤ e*(fun _ => (1:ℝ)) r := by
    rw [mul_one]
    obtain ⟨u,ineq⟩ := Arena.witness (pay _ x) (pay _ z) (choices (terms j) t () r)
    refine ineq.trans ?_
    unfold pay
    cases u.target with
    | inl _ => simpa using p
    | inr v => exact h v
  change |(rolls.map (f x)).sum / 36 - (rolls.map (f z)).sum / 36| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<36),div_le_iff₀ (by norm_num)]
  have g := sum_gap _ _ _ _ _ le
  have m : (rolls.map (fun _ => (1:ℝ))).sum = 36 := by
    rw [List.map_const',List.sum_replicate,Bear.mass.1]
    norm_num
  rwa [m] at g

theorem stable (j : Bool) (y u : Table) {e : ℝ} (p : 0 ≤ e)
    (h : ∀ s, 2*|y s-u s| ≤ e) (s : State) :
    |price j y s-price j u s| ≤ e := by
  have test (x : Table) (hx : ∀ t, |x t-price j u t| ≤ e) (t : State) :
      |T _ (before j y) x t - price j u t| ≤ e := by
    rw [eval]
    have k := (quote_gap t.2.1 (wait j x t) (wait j (price j u) t) (y t) (u t)).trans
      (max_le (wait_gap j p hx t) (h t))
    rwa [fixes] at k
  have a := enclose _ (before j y) (fun t => price j u t-e) (fun t => price j u t+e)
    (fun t => by
      have z := test (fun v => price j u v-e) (fun v => by simp [abs_of_nonneg p]) t
      dsimp only
      linarith only [(abs_le.mp z).1])
    (fun t => by
      have z := test (fun v => price j u v+e) (fun v => by simp [abs_of_nonneg p]) t
      dsimp only
      linarith only [(abs_le.mp z).2])
  have x : price j u s-e ≤ price j y s := a.1 s
  have z : price j y s ≤ price j u s+e := a.2 s
  exact abs_le.mpr ⟨by linarith only [x],by linarith only [z]⟩

#print axioms stable
end
end DoubleSix.Center
