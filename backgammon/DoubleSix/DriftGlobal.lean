import DoubleSix.DriftError

/-! Combine the finite alternating calculation, stationary comparisons
and perturbation test. Every global fixed point coincides on the chosen
threshold region of the owned game. -/
namespace DoubleSix.Drift
open DoubleSix.Owned DoubleSix.Unlimited DoubleSix.Full Filter Topology
noncomputable section
variable {k n : ℕ} {j : Bool} {w : ℕ → Node → ℝ}
variable {lo hi x y h z : Node → ℝ} {K M : ℝ}

theorem rows :
    Inside k (price lo) (price hi) x ↔ Tracks k false x x lo ∧ Tracks k true x x hi := by
  constructor
  · intro a
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro v t i
    · exact (a (v,false,some i) ⟨t,by simp⟩).1
    · simpa [price,see] using (a (v,true,some i) ⟨t,by simp⟩).1
    · simpa [price,see] using (a (v,true,some i) ⟨t,by simp⟩).2
    · exact (a (v,false,some i) ⟨t,by simp⟩).2
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨v,r,_|i⟩ t
  · exact (t.2 rfl).elim
  cases r
  · exact ⟨a v t.1 i,d v t.1 i⟩
  · simpa [price,see] using And.intro (b v t.1 i) (c v t.1 i)

theorem invariant (lower : Directed k j true hi lo) (upper : Directed k j false lo hi)
    (x : Node → ℝ) (a : Inside k (price lo) (price hi) x) :
    Inside k (price lo) (price hi) (F j x) := by
  obtain ⟨p,q⟩ := rows.mp a
  exact rows.mpr ⟨advance q lower,advance p upper⟩

theorem contain (seed : w 0 = start k)
    (valid : ∀ i ≤ n, Coupled k j (phase i) (w i) (w (i+1))) (odd : phase n = true)
    (f : F j x = x) : Inside k (price (w (n+1))) (price (w n)) x := by
  have p := pair seed valid f
  rw [odd] at p
  exact rows.mpr ⟨⟨p.2.1,p.1.2⟩,⟨p.1.1,p.2.2⟩⟩

theorem certified (seed : w 0 = start k)
    (valid : ∀ i ≤ n, Coupled k j (phase i) (w i) (w (i+1))) (odd : phase n = true)
    (upper : Directed k j false (w (n+1)) (w n))
    (c : Checks k j (price (w (n+1))) (price (w n)) h z K)
    (big : 1 ≤ M) (peak : ∀ i, activeRow k i → h i ≤ M) :
    ∃ x, F j x = x ∧ Inside k (price (w (n+1))) (price (w n)) x ∧
      (∀ y, F j y = y → ∀ s, activeRow k s → x s = y s) ∧
      (∀ y, Inside k (price (w (n+1))) (price (w n)) y →
        (∀ e : ℝ, (∀ s, activeRow k s → |y s-F j y s| ≤ e) → Near k h y x e) ∧
        (∀ t : ℕ, Near k h ((F j)^[t] y) x ((1-1/M)^t*(1/K))) ∧
        ∀ s, activeRow k s → Tendsto (fun t : ℕ => (F j)^[t] y s) atTop (𝓝 (x s))) := by
  obtain ⟨x,_,p⟩ := normalized_extrema j
  have f := p.lowEq
  have a := contain seed valid odd f
  have lower := directed (valid n le_rfl)
  rw [odd] at lower
  have inv := invariant lower upper
  refine ⟨x,f,a,fun y g => unique c a (contain seed valid odd g) f g,?_⟩
  intro y b
  refine ⟨?_,?_,converges c b a inv f big peak⟩
  · intro e r
    apply error c b a (inv _ b) (inv _ a)
    simpa only [f,sub_self,sub_zero] using r
  · intro t
    have eq : (F j)^[t] x = x := Function.IsFixedPt.iterate f t
    simpa only [eq] using rate c b a inv big peak t

#print axioms certified
end
end DoubleSix.Drift
