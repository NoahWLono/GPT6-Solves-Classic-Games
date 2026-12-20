import DoubleSix.InfMoments

/-! All rational polynomials are preserved by a shift. A simple
root cannot be moved, even infinitesimally. -/
namespace DoubleSix.Inf
noncomputable section
open Filter Hyperreal Polynomial

theorem fixed_iff (x : ℝ) : IsAlgebraic ℚ x ↔ ∀ p : Shift, p.map x = ordinary x := by
  constructor
  · intro alg p
    have ex : ∃ q : ℚ[X], q ≠ 0 ∧ eval₂ (Rat.castHom ℝ) x q = 0 := by
      obtain ⟨q,h,v⟩ := alg
      exact ⟨q,h,v⟩
    obtain ⟨q,z,d,_⟩ := minimal _ _ ex
    have e : ordinary.comp (Rat.castHom ℝ) = p.map.comp (Rat.castHom ℝ) := by
      ext a
      simp
    have vanish : eval₂ ordinary (p.map x) (q.map (Rat.castHom ℝ)) = 0 := by
      rw [eval₂_map,e,← eval₂_map,eval₂_at_apply,← eval₂_eq_eval_map,z,map_zero]
    rw [eval₂_eq_eval_map] at z
    rw [eval₂_eq_eval_map,← derivative_map] at d
    obtain ⟨r,t⟩ := dvd_iff_isRoot.mpr z
    rw [t] at d vanish
    have nz : r.eval x ≠ 0 := by simpa [derivative_mul] using d
    have close := matching (e:=RingHom.id ℝ) (f:=ordinary) (fun k => isSt_refl_real k)
      (p.near x) r
    rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at vanish
    exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_right (away close nz))
  intro h
  by_contra free
  obtain ⟨p,gt⟩ := Shift.improved free
  have eq : ∀ᶠ i in hyperfilter ℕ, p.atStep x i = x :=
    (p.itself x).eq (show p.Shows x (fun _ => x) from (h p).symm)
  obtain ⟨_,lt,same⟩ := (gt.and eq).exists
  exact lt.ne same.symm

theorem Shift.constant (p : Shift) {x : ℝ} (alg : IsAlgebraic ℚ x) :
    p.Shows x (fun _ => x) := ((fixed_iff x).mp alg p).symm

#print axioms fixed_iff
end
end DoubleSix.Inf
