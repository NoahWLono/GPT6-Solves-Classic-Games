import DoubleSix.CashActions

/-! Single-pass generation of a witness. The charge halves at each
step. A successful test at any step suffices and success is eventual. -/
namespace DoubleSix.Cash.Code
open Function
variable {S : Type} {i : Bool} {a x y : S → ℝ} {G : Game S}

theorem gap_mono (order : x ≤ y) (t : Tree S) (ok : preserves i a x t) :
    preserves i a y t := by
  induction t with
  | pay _ | next _ => trivial
  | fork p l r il ir =>
    exact ⟨fun h => (ok.1 h).trans_le (bell_mono i order r),
      fun h => (ok.2.1 h).trans_le (bell_mono i order l),il ok.2.2.1,ir ok.2.2.2⟩
  | toss w _ _ il ir => exact ⟨il ok.1,ir ok.2⟩
  | raise _ ih => exact ih ok

def toll (n : ℕ) : ℚ := 1 / 2^n

noncomputable section
theorem toll_pos (n : ℕ) : (0:ℝ) < toll n := by
  simp only [toll,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  positivity

theorem falls : Antitone (fun n => (toll n : ℝ)) := by
  intro n m h
  simp only [Rat.cast_le,toll]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

def series (G : Game S) (i : Bool) : ℕ → S → ℝ
| 0 => initial
| n+1 => fee G i (toll n) (series G i n)

theorem compare_fee (G : Game S) (i : Bool) {d e : ℝ}
    (f : d ≤ e) (h : x ≤ y) : fee G i e x ≤ fee G i d y :=
  fun s => max_le_max le_rfl (sub_le_sub (increasing G i h s) f)

theorem rise (G : Game S) (i : Bool) : Monotone (series G i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun s => le_max_left _ _
  | succ n ih => exact compare_fee G i (falls (Nat.le_succ n)) ih

theorem under (ok : Rules G) (i : Bool) (n : ℕ) :
    series G i n ≤ ordinary G i n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    -- A floor needs a lower barrier for the uncharged iteration.
    intro s
    rw [series,fee,ordinary,iterate_succ_apply']
    apply max_le
    · have h : initial ≤ ordinary G i (n+1) := ordinary_inc ok i (Nat.zero_le _)
      rw [ordinary,iterate_succ_apply'] at h
      exact h s
    exact (sub_le_self _ (toll_pos n).le).trans (increasing G i ih s)

theorem catch_up (G : Game S) (i : Bool) (k n : ℕ) :
    charged G i (1/(k+1:ℝ)) n ≤ series G i (k+n) := by
  induction n with
  | zero => exact rise G i (Nat.zero_le k)
  | succ n ih =>
    rw [charged,iterate_succ_apply',← Nat.add_assoc,series]
    apply compare_fee G i _ ih
    apply (falls (Nat.le_add_right k n)).trans
    simp only [toll,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.lt_two_pow_self (n:=k)

theorem eventually_good [Finite S] (ok : Rules G)
    (least : IsLeast {x | step G i x=x} a) (edge : ∀ s, -4 < a s) :
    ∃ m, ∀ n, m ≤ n → good G i a (series G i n) := by
  obtain ⟨p,k,h⟩ := obtain_precision ok least edge
  refine ⟨k+p,fun n hn s => ?_⟩
  have le := (catch_up G i k p).trans (rise G i hn)
  exact ⟨(h s).1.trans_le (le s),gap_mono le _ (h s).2⟩

def witness (ok : Rules G) (fx : step G i a = a) (lower : initial ≤ a)
    (n : ℕ) (t : good G i a (series G i n)) : Witness G i a := by
  have top := (increasing G i).iterate n lower
  have stay : (step G i)^[n] a = a := IsFixedPt.iterate fx n
  refine ⟨n,toll n,series G i n,toll_pos n,under ok i n,top.trans stay.le,fx,
    fun s => (t s).2,?_⟩
  intro s
  have le := rise G i (Nat.le_succ n) s
  change series G i n s ≤ series G i (n+1) s at le
  rw [series,fee] at le
  exact le_sub_iff_add_le.mp ((le_max_iff.mp le).resolve_left (not_le.mpr (t s).1))

#print axioms eventually_good
#print axioms witness
end
end DoubleSix.Cash.Code
