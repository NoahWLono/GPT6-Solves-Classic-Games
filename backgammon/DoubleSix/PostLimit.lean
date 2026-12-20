import DoubleSix.Phases
import DoubleSix.Sextic

/-! The phase theorem at the standard post-Crawford opening. -/
namespace DoubleSix.Boundary
open DoubleSix.Series DoubleSix.Coordinate
open Filter Topology

theorem sparse : Sparse H := by
  intro v w h
  have g : Compare (terms v) (terms w) Eq unit unit := by
    constructor
    · rintro c _ rfl
      exact ⟨rfl,rfl⟩
    · rintro c _ rfl p l
      cases p
      · rw [identity,identity]
        apply h _ (pts c l)
        unfold points stake Cube.factor
        split_ifs <;> decide
      exact le_rfl
    · rintro c _ rfl a
      refine Or.inr ⟨a,?_,rfl⟩
      rw [identity,identity]
      exact h 1 ⟨by decide,by decide⟩ (by decide)
  simpa [H] using g.opening (i:=0) (j:=0) rfl rfl

theorem limit_law {t : ℝ} (r : Root H t) :
    ∃ d ∈ BitCycle.delays, ∃ c : ℕ → ℝ, ∀ i, 1/t^5 ≤ c i ∧ c i ≤ 1 ∧ c (i+d) = c i ∧
      ∀ k : ℕ, 0 < k →
        Tendsto (fun n => t^(d*n+i) * P k (d*n+i)) atTop (𝓝 (c i)) := by
  obtain ⟨d,h,c,g⟩ := phases (sequence Nat.one_pos) r sparse
  refine ⟨d,h,c,fun i => ⟨(g i).1,(g i).2.1,(g i).2.2.1,?_⟩⟩
  intro k hk
  rw [independent hk Nat.one_pos]
  exact (g i).2.2.2

theorem combine {u : ℕ → ℝ} {x : ℝ} {d : ℕ} (p : 0 < d)
    (h : ∀ i : ℕ, Tendsto (fun n => u (d*n+i)) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε e
  choose N hN using fun i : Fin d => Metric.tendsto_atTop.mp (h i.val) ε e
  let M := Finset.univ.sup N
  refine ⟨d*M,fun n hn => ?_⟩
  let i : Fin d := ⟨n%d,Nat.mod_lt n p⟩
  have a := Nat.le_div_iff_mul_le p |>.mpr (show M*d ≤ n by rw [Nat.mul_comm]; exact hn)
  have g := hN i (n/d) ((Finset.le_sup (f:=N) (Finset.mem_univ i)).trans a)
  change dist (u (d*(n/d)+n%d)) x < ε at g
  rw [Nat.div_add_mod] at g
  exact g

theorem twelve {t : ℝ} (r : Root H t) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => P k (n+12) / P k n) atTop (𝓝 (1/t^12)) := by
  obtain ⟨d,hd,c,h⟩ := limit_law r
  have a : 0 < d ∧ d ∣ 12 := by
    simp only [BitCycle.delays,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have b (i j) : c (i+d*j) = c i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,(h _).2.2.1,ih]
  have z (i) : c (i+12) = c i := by
    obtain ⟨j,hj⟩ := a.2
    rw [hj,b]
  apply combine a.1
  intro i
  have tpos := zero_lt_one.trans_le r.1
  have u := (h (i+12)).2.2.2 k hk
  rw [z] at u
  have y := u.div ((h i).2.2.2 k hk)
    (ne_of_gt ((div_pos zero_lt_one (pow_pos tpos _)).trans_le (h i).1))
  rw [div_self (ne_of_gt ((div_pos zero_lt_one (pow_pos tpos _)).trans_le (h i).1))] at y
  apply (y.div_const (t^12)).congr
  intro n
  simp only [Pi.div_apply,← Nat.add_assoc,pow_add t (d*n+i) 12,mul_assoc]
  rw [mul_div_mul_left _ _ (pow_pos tpos (d*n+i)).ne',mul_div_assoc, mul_div_cancel_left₀ _
    (pow_pos tpos 12).ne']

#print axioms sparse
#print axioms limit_law
#print axioms twelve
end DoubleSix.Boundary
