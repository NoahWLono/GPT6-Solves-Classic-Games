import DoubleSix.CashTree

/-! A positive charge per surviving turn is compatible with every
strict branch comparison at the least fixed point. It suffices to
charge a finite iteration with a floor. -/
namespace DoubleSix.Cash
open Filter Topology Function Set
noncomputable section
variable {S : Type} {G : Game S} {i : Bool} {a v : S → ℝ}

def initial (_ : S) : ℝ := -4

theorem safe_base (ok : Rules G) (i : Bool) : initial ≤ step G i initial := by
  have h (t : Tree S) (ht : valid t) (q : quiet i t) : -4 ≤ bell i initial t := by
    induction t with
    | pay p =>
      have b : |signed i p| ≤ 3 := (abs_signed i p).le.trans ht.2
      change -4 ≤ signed i p
      linarith [(abs_le.mp b).1]
    | next s => exact le_rfl
    | fork p l r il ir =>
      rw [bell]
      split
      · exact le_max_of_le_left (il ht.1 q.1)
      next ne => exact le_min (il ht.1 q.1) (ir ht.2 (q.2 ne))
    | toss w l r il ir => exact w.lower (il ht.1 q.1) (ir ht.2 q.2)
    | raise t ih => exact q.elim
  exact fun s => h _ (ok.awards s) (ok.closed i s)

def ordinary (G : Game S) (i : Bool) (n : ℕ) := (step G i)^[n] initial

def preserves (i : Bool) (a v : S → ℝ) : Tree S → Prop
| .pay _ | .next _ => True
| .fork _ l r =>
    (bell i a l < bell i a r → bell i a l < bell i v r) ∧
    (bell i a r < bell i a l → bell i a r < bell i v l) ∧
    preserves i a v l ∧ preserves i a v r
| .toss _ l r => preserves i a v l ∧ preserves i a v r
| .raise t => preserves i a v t

/-- In a neighborhood of any preserving vector all strict tests hold. -/
theorem open_at (t : Tree S) (ok : preserves i a v t) :
    ∀ᶠ u in 𝓝 v, preserves i a u t := by
  have gap (l r : Tree S) (p : bell i a l < bell i a r → bell i a l < bell i v r) :
      ∀ᶠ u in 𝓝 v, bell i a l < bell i a r → bell i a l < bell i u r := by
    by_cases h : bell i a l < bell i a r
    · exact (((continuous_bell i r).tendsto v).eventually (lt_mem_nhds (p h))).mono
        fun _ b _ => b
    exact Eventually.of_forall (fun _ b => (h b).elim)
  induction t with
  | pay _ | next _ => exact Eventually.of_forall fun _ => trivial
  | fork p l r il ir =>
    exact (gap l r ok.1).and ((gap r l ok.2.1).and
      ((il ok.2.2.1).and (ir ok.2.2.2)))
  | toss w l r il ir => exact (il ok.1).and (ir ok.2)
  | raise _ ih => exact ih ok

theorem own (i : Bool) (a : S → ℝ) (t : Tree S) : preserves i a a t := by
  induction t with
  | pay _ | next _ => trivial
  | fork _ _ _ l r => exact ⟨id,id,l,r⟩
  | toss _ _ _ l r => exact ⟨l,r⟩
  | raise _ h => exact h

def good (G : Game S) (i : Bool) (a v : S → ℝ) :=
  ∀ s, -4 < v s ∧ preserves i a v (G s)

theorem neighborhood [Finite S] (h : good G i a v) : ∀ᶠ u in 𝓝 v, good G i a u := by
  apply eventually_all.mpr
  intro s
  exact (((continuous_apply s).tendsto v).eventually (lt_mem_nhds (h s).1)).and
    (open_at _ (h s).2)

def fee (G : Game S) (i : Bool) (d : ℝ) (x : S → ℝ) (s : S) :=
  max (-4) (step G i x s - d)

def charged (G : Game S) (i : Bool) (d : ℝ) (N : ℕ) := (fee G i d)^[N] initial

theorem charge_inc (G : Game S) (i : Bool) (d : ℝ) : Monotone (charged G i d) :=
  (show Monotone (fee G i d) from fun _ _ h s => max_le_max le_rfl
    (sub_le_sub (increasing G i h s) le_rfl)).monotone_iterate_of_le_map
    (show initial ≤ fee G i d initial from fun _ => le_max_left _ _)

theorem ordinary_inc (ok : Rules G) (i : Bool) : Monotone (ordinary G i) :=
  (increasing G i).monotone_iterate_of_le_map (safe_base ok i)

theorem free (ok : Rules G) (i : Bool) (N : ℕ) : charged G i 0 N = ordinary G i N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [charged,iterate_succ_apply']
    rw [charged] at ih
    rw [ih]
    funext s
    have h : -4 ≤ ordinary G i (n+1) s := ordinary_inc ok i (Nat.zero_le _) s
    rw [fee,sub_zero,ordinary,ordinary,iterate_succ_apply']
    rw [ordinary,iterate_succ_apply'] at h
    exact max_eq_right h

theorem cheaper (ok : Rules G) (i : Bool) {d : ℝ} (p : 0 ≤ d) (N : ℕ) :
    charged G i d N ≤ ordinary G i N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    have h : initial ≤ ordinary G i (n+1) := ordinary_inc ok i (Nat.zero_le _)
    rw [charged] at ih
    rw [charged,iterate_succ_apply']
    intro s
    refine max_le (h s) ?_
    rw [ordinary,iterate_succ_apply']
    exact (sub_le_self _ p).trans (increasing G i ih s)

theorem continuous_fee (G : Game S) (i : Bool) (N : ℕ) :
    Continuous (fun d => charged G i d N) := by
  induction N with
  | zero => exact continuous_const
  | succ n ih =>
    unfold charged at *
    simp only [iterate_succ_apply']
    apply continuous_pi
    intro s
    exact continuous_const.max ((((continuous_apply s).comp
      (continuous_step G i)).comp ih).sub continuous_id)

structure Witness (G : Game S) (i : Bool) (a : S → ℝ) where
  n : ℕ
  d : ℝ
  v : S → ℝ
  pos : 0 < d
  low : v ≤ ordinary G i n
  high : ordinary G i n ≤ a
  fixed : step G i a = a
  apart : ∀ s, preserves i a v (G s)
  slack : ∀ s, v s+d ≤ step G i v s

theorem obtain_precision [Finite S] (ok : Rules G)
    (least : IsLeast {x | step G i x=x} a) (edge : ∀ s, -4 < a s) :
    ∃ n k : ℕ, good G i a (charged G i (1/((k:ℝ)+1)) n) := by
  have lower : initial ≤ a := fun s => (edge s).le
  have fx : step G i a = a := least.1
  obtain ⟨u,w,h⟩ := Extrema.bounds _ _ _ (increasing G i) (continuous_step G i)
    lower (safe_base ok i) fx.le
  have eq : u = a := le_antisymm (h.ordered.2.1.trans h.ordered.2.2) (least.2 h.lowEq)
  have target : good G i a a := fun s => ⟨edge s,own _ _ _⟩
  have lim : Tendsto (ordinary G i) atTop (𝓝 a) := by rw [← eq]; exact h.lower
  obtain ⟨n,hn⟩ := (lim.eventually (neighborhood target)).exists
  have g : Tendsto (fun d => charged G i d n) (𝓝 0) (𝓝 (ordinary G i n)) := by
    rw [← free ok i]
    exact (continuous_fee G i n).tendsto 0
  exact ⟨n, ((g.comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (neighborhood hn)).exists⟩

def funded (ok : Rules G) (fx : step G i a = a) (lower : initial ≤ a)
    (n : ℕ) (d : ℝ) (pos : 0 < d) (t : good G i a (charged G i d n)) :
    Witness G i a := by
  have top := (increasing G i).iterate n lower
  have stay : (step G i)^[n] a = a := IsFixedPt.iterate fx n
  refine ⟨n,d,charged G i d n,pos,cheaper ok i pos.le n,top.trans stay.le,fx,
    fun s => (t s).2,?_⟩
  intro s
  have le := charge_inc G i d (Nat.le_succ n) s
  change charged G i d n s ≤ charged G i d (n+1) s at le
  rw [charged,charged,iterate_succ_apply',fee] at le
  exact (le_sub_iff_add_le.mp ((le_max_iff.mp le).resolve_left
    (not_le.mpr (t s).1)))

theorem obtain_witness [Finite S] (ok : Rules G)
    (least : IsLeast {x | step G i x=x} a) (edge : ∀ s, -4 < a s) :
    Nonempty (Witness G i a) := by
  obtain ⟨n,k,t⟩ := obtain_precision ok least edge
  exact ⟨funded ok least.1 (fun s => (edge s).le) n (1/((k:ℝ)+1)) (by positivity) t⟩

#print axioms obtain_witness
end
end DoubleSix.Cash
