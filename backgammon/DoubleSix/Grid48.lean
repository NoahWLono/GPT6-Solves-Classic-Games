import DoubleSix.Grid

/-! A conditional certificate criterion. The integer comparisons in the
full native audit are the hypothesis `gap`, not a new Lean axiom. -/
namespace DoubleSix.Rules.Race
open DoubleSix.Arena

theorem full_budget : (65:ℝ)*36^11 ≤ ((41042:ℝ)-1)*2^48 := by norm_num
theorem below_budget : (65:ℝ)*36^11 > ((41042:ℝ)-1)*2^47 := by norm_num

/-- Under the projected gap and local residual tests, a selected
nonterminal child has exactly the true best price. -/
theorem grid48 {S : Type} [Fintype S] (G : Layout S) (g : Game G) (v : S → ℝ)
    (residual : ∀ s, atHome (G.board s) → |v s-T G g v s| ≤ 1/(2*2^48))
    (s t : S) (a : atHome (G.board s)) (b : atHome (G.board t))
    {i j : ℕ}
    (ds : initialDigits (36^11) (2+value G g s) i)
    (dt : initialDigits (36^11) (2+value G g t) j)
    (gap : value G g s = value G g t ∨ i+41042 ≤ j)
    (pick : v t ≤ v s) :
    value G g t = value G g s := by
  have e := home_rounding G g v (by positivity) residual s a
  have f := home_rounding G g v (by positivity) residual t b
  apply add_left_cancel (a := (2:ℝ))
  apply best_stable (x' := 2+v s) (y' := 2+v t) (g := 41042)
      (by positivity) (by positivity) full_budget ds dt
  · exact gap.imp (congrArg (2+·)) id
  · simpa using e
  · simpa using f
  · exact add_le_add le_rfl pick

#print axioms grid48
end DoubleSix.Rules.Race
