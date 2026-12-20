import DoubleSix.Stochastic
namespace DoubleSix.Stakes
open Filter Topology

/-- The analytical part of the signed-tail test. A is the increasing
sequence of positive payouts collected by time n, with finite limit a.
B collects negative payouts as positive magnitudes. C bounds the signed
continuation using a rank-derived win probability, and T is the survival tail.
No boundedness of B or of the expected terminal stake is assumed. -/
theorem no_escape (A B C T : ℕ → ℝ) (a security K : ℝ)
    (positiveLimit : Tendsto A atTop (𝓝 a))
    (monoB : Monotone B)
    (stops : Tendsto T atTop (𝓝 0))
    (truncated : ∀ n, security ≤ A n - B n + C n)
    (rankBound : ∀ n, C n ≤ 3*T n + K*(a-A n)) :
    ∃ b : ℝ, Tendsto B atTop (𝓝 b) ∧ security ≤ a-b := by
  have upper (m : ℕ) : B m ≤ a-security := by
    have lim : Tendsto (fun n => A n + 3*T n + K*(a-A n) - security)
        atTop (𝓝 (a-security)) := by
      have h := ((positiveLimit.add (stops.const_mul 3)).add
        ((tendsto_const_nhds (x := a) |>.sub positiveLimit).const_mul K)).sub
          (tendsto_const_nhds (x := security))
      simpa using h
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop m] with n mn
    linarith [truncated n,rankBound n,monoB mn]
  have bounded : BddAbove (Set.range B) := ⟨a-security,by
    rintro _ ⟨m,rfl⟩; exact upper m⟩
  have conv := tendsto_atTop_ciSup monoB bounded
  refine ⟨_, conv, ?_⟩
  have limit := le_of_tendsto conv (Eventually.of_forall upper)
  linarith

#print axioms no_escape
end DoubleSix.Stakes
