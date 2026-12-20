import DoubleSix.PriceBook

/-! Bounds on the value of cube ownership. The map obtained by cutting
at every nonviolating node is a bounded, stopping game. This lets us use
a local maximum principle even for a solution of the uncapped equations. -/
namespace DoubleSix.Premium
open DoubleSix.Rules DoubleSix.Unlimited DoubleSix.Arena DoubleSix.Full
open DoubleSix.Executable (terms)
open DoubleSix.Bear (rolls mass sum_mono)

noncomputable def regular := terms (unitRoll false)

def select (i : Bool) (s : Node) : Node := (s.1,s.2.1,some i)

def owns (i : Bool) (x : Node → ℝ) (s : Node) := x (select i s)

noncomputable def base : Node → ℝ := value _ (game regular)

theorem projected (j i : Bool) (x : Node → ℝ) (s : Node) :
    R false (owns i x) s = R j x (select i s) := by
  rcases s with ⟨v,p,c⟩
  have win (l : Side) : regular.win p c l =
      1 * (terms (unitRoll j)).win p (some i) l := by
    simp [regular,terms,unitRoll,Cube.factor]
  have w := Transport.scaled regular (terms (unitRoll j)) (owns i x) x v p c (some i)
    (by norm_num : (0:ℝ) ≤ 1) win (fun _ _ => (one_mul _).symm)
  rw [one_mul] at w
  exact w

theorem compare (f g : Node → ℝ)
    (bad : ∀ s, g s < f s → f s ≤ R false f s ∧ R false g s ≤ g s) : f ≤ g := by
  classical
  let cut : Game (layout Rights) := fun s =>
    if g s < f s then game regular s else .leaf (.inl (f s))
  have low : f ≤ T _ cut f := by
    intro s
    by_cases w : g s < f s
    · simpa only [T,cut,if_pos w] using (show f s ≤ T _ (game regular) f s from (bad s w).1)
    · simp [T,cut,w,fold,post]
  have high : T _ cut g ≤ g := by
    intro s
    by_cases w : g s < f s
    · simpa only [T,cut,if_pos w] using (show T _ (game regular) g s ≤ g s from (bad s w).2)
    · simpa [T,cut,w,fold,post] using (not_lt.mp w)
  exact (enclose _ cut f g low high).1.trans (enclose _ cut f g low high).2

variable (j : Bool) {x : Node → ℝ} (fx : F j x = x)
include fx

theorem control (s : Node) :
    (if s.2.1 then owns false x s = R false (owns false x) s ∧
        owns true x s = min (R false (owns true x) s) (max (-1) (2*owns false x s))
      else owns false x s = max (R false (owns false x) s) (min 1 (2*owns true x s)) ∧
        owns true x s = R false (owns true x) s) := by
  rw [projected j,projected j]
  have a := (congrFun fx (select false s)).symm
  have b := (congrFun fx (select true s)).symm
  rcases s with ⟨v,p,c⟩
  cases p <;> simp only [owns,select,F,mayOffer,afterTake,Bool.not_false,Bool.not_true,
    not_false_eq_true,Option.some.injEq,reduceCtorEq,or_true,false_or,if_true,if_false] at a b ⊢
  · rw [b]
    exact ⟨a,rfl⟩
  · rw [a]
    exact ⟨rfl,b⟩

theorem sandwiches : owns true x ≤ base ∧ base ≤ owns false x := by
  apply enclose
  · intro s
    have w := control j fx s
    split at w
    · exact w.2.le.trans (min_le_left _ _)
    · exact w.2.le
  · intro s
    have w := control j fx s
    split at w
    · exact w.1.ge
    · exact (le_max_left _ _).trans w.1.ge

omit fx in
theorem affine (u : Node → ℝ) {a b : ℝ} (pos : 0 ≤ a)
    (win : ∀ z : ℝ, -3 ≤ z → z ≤ 3 → z ≤ a*z + b) (s : Node) :
    R false (fun t => a*u t+b) s ≤ a * R false u s + b := by
  let v (t : Node) := a*u t + b
  let X (r : Roll) := fold (pay _ v) (choices regular s s.2.2 r)
  let Y (r : Roll) := fold (pay _ u) (choices regular s s.2.2 r)
  have leaf (r : Roll) (m : Plays s r) :
      pay _ v (next regular s s.2.2 r m) ≤ a*pay _ u (next regular s s.2.2 r m)+b := by
    by_cases done : finished m.val.2.swap
    · simp only [next,dif_pos done,pay,Sum.elim_inl,id]
      have w := (unit_bound false).2 s.2.1 s.2.2 m.val.2.2
      apply win
      · unfold regular terms
        dsimp
        exact_mod_cast w.1
      · unfold regular terms
        dsimp
        exact_mod_cast w.2
    · simp [next,dif_neg done,pay,v]
  have each (r : Roll) : X r ≤ a * Y r + b := by
    obtain ⟨⟨m,em⟩,mx⟩ := all_actions regular s s.2.2 r (pay _ v)
    obtain ⟨⟨n,en⟩,ny⟩ := all_actions regular s s.2.2 r (pay _ u)
    by_cases turn : s.2.1 = true
    · have e := mx n
      rw [if_pos turn] at e
      have y := leaf r n
      rw [← en] at y
      exact e.trans y
    · have e := ny m
      rw [if_neg turn] at e
      exact em.le.trans ((leaf r m).trans (add_le_add_right (mul_le_mul_of_nonneg_left e pos) b))
  have total (l : List Roll) :
      (l.map X).sum ≤ a*(l.map Y).sum + l.length*b := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      linarith [each r]
  have m := total rolls
  rw [mass.1] at m
  push_cast at m
  change (rolls.map X).sum / 36 ≤ a*((rolls.map Y).sum / 36) + b
  linarith

theorem shape {a b : ℝ} (pos : 0 ≤ a)
    (win : ∀ z : ℝ, -3 ≤ z → z ≤ 3 → z ≤ a*z+b)
    (offer : ∀ z : ℝ, min 1 (2*z) ≤ a*z+b)
    (reply : ∀ z : ℝ, z ≤ a*max (-1) (2*z)+b) (s : Node) :
    owns false x s ≤ a*owns true x s + b := by
  suffices owns false x ≤ (fun t => a*owns true x t + b) from this s
  apply compare
  intro q gt
  change a*owns true x q+b < owns false x q at gt
  have m := affine (owns true x) pos win q
  have h := control j fx q
  split at h
  · have eq : owns true x q = R false (owns true x) q := by
      rcases min_choice (R false (owns true x) q) (max (-1) (2*owns false x q)) with e|e
      · exact h.2.trans e
      · have w := h.2.trans e
        rw [w] at gt
        exact (not_lt_of_ge (reply _) gt).elim
    refine ⟨h.1.le,m.trans ?_⟩
    exact (congrArg (fun z => a*z+b) eq).ge
  · have eq : owns false x q = R false (owns false x) q := by
      rcases max_choice (R false (owns false x) q) (min 1 (2*owns true x q)) with e|e
      · exact h.1.trans e
      · exact (not_lt_of_ge ((h.1.trans e).le.trans (offer _)) gt).elim
    refine ⟨eq.le,m.trans ?_⟩
    exact (congrArg (fun z => a*z+b) h.2).ge

theorem hull (s : Node) :
    owns true x s ≤ owns false x s ∧
    2*(owns false x s - owns true x s) ≤ 1 ∧
    5*owns false x s ≤ 4*owns true x s + 3 ∧
    4*owns false x s ≤ 5*owns true x s + 3 := by
  have a := sandwiches j fx
  refine ⟨(a.1 s).trans (a.2 s),?_,?_,?_⟩
  · have h := shape j fx (a:=1) (b:=1/2) (by norm_num)
      (by intros; linarith) (by intro z; rw [min_def]; split <;> linarith)
      (by intro z; rw [max_def]; split <;> linarith) s
    linarith
  · have h := shape j fx (a:=4/5) (b:=3/5) (by norm_num)
      (by intros; linarith) (by intro z; rw [min_def]; split <;> linarith)
      (by intro z; rw [max_def]; split <;> linarith) s
    linarith
  · have h := shape j fx (a:=5/4) (b:=3/4) (by norm_num)
      (by intros; linarith) (by intro z; rw [min_def]; split <;> linarith)
      (by intro z; rw [max_def]; split <;> linarith) s
    linarith

#print axioms hull
end DoubleSix.Premium
