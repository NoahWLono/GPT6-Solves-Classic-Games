import DoubleSix.Tail

/-!
A finite set of live pre-roll states in fixed-player coordinates. The
extra state, beyond the board, is arbitrary. Pre-roll choices can be nested
max/min (including offer, response and pass). Post-roll choices must list
legal full turns. Terminal rewards, including continuation values at already
solved lower match scores, are constants at this layer.
-/
namespace DoubleSix.Arena
open DoubleSix.Rules
open DoubleSix.Bear (rolls)
open Function
inductive Choice (X : Type) where
| leaf (x : X)
| high (l r : Choice X)
| low (l r : Choice X)

variable {X : Type}

def fold (f : X → ℝ) : Choice X → ℝ
| .leaf x => f x
| .high l r => max (fold f l) (fold f r)
| .low l r => min (fold f l) (fold f r)

theorem attained (f : X → ℝ) (t : Choice X) : ∃ x, fold f t = f x := by
  induction t with
  | leaf x => exact ⟨x,rfl⟩
  | high a b ha hb =>
    rw [fold]
    rcases max_choice (fold f a) (fold f b) with h|h
    · rw [h]; exact ha
    · rw [h]; exact hb
  | low a b ha hb =>
    rw [fold]
    rcases min_choice (fold f a) (fold f b) with h|h
    · rw [h]; exact ha
    · rw [h]; exact hb

theorem monotone_fold {f g : X → ℝ} (le : ∀ x, f x ≤ g x) (t : Choice X) :
    fold f t ≤ fold g t := by
  induction t with
  | leaf x => exact le x
  | high _ _ ha hb => exact max_le_max ha hb
  | low _ _ ha hb => exact min_le_min ha hb

theorem witness (f g : X → ℝ) (t : Choice X) :
    ∃ x, |fold f t - fold g t| ≤ |f x - g x| := by
  induction t with
  | leaf x => exact ⟨x,le_rfl⟩
  | high a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have h := (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max hx hy)
    exact (le_max_iff.mp h).elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩)
  | low a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have h := (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max hx hy)
    exact (le_max_iff.mp h).elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩)

structure Layout (S : Type) where
  board : S → Board
  valid : ∀ s, Valid 15 (board s)
  unlocked : ∀ s, Rules.unlocked (board s)
  live : ∀ s, ¬finished (board s)

variable {S : Type} (G : Layout S)

structure Leaf (s : S) (r : Roll) where
  play : Result
  legal : r ∈ rolls → play ∈ moves (G.board s) r.1 r.2
  target : ℝ ⊕ S
  follows : ∀ t, target = .inr t → G.board t = play.2.swap

abbrev Plan (s : S) := ℝ ⊕ ((r : Roll) → Choice (Leaf G s r))
abbrev Game := (s : S) → Choice (Plan G s)

noncomputable def pay (u : S → ℝ) {s : S} {r : Roll} (l : Leaf G s r) :=
  l.target.elim id u

noncomputable def post (u : S → ℝ) {s : S} (p : Plan G s) : ℝ :=
  p.elim id (fun policy =>
    (rolls.map fun r => fold (pay G u) (policy r)).sum / 36)

noncomputable def T (g : Game G) (u : S → ℝ) (s : S) := fold (post G u) (g s)

theorem mono (g : Game G) : Monotone (T G g) := by
  intro u v h s
  apply monotone_fold
  rintro (p|policy)
  · exact le_rfl
  · unfold post
    simp only [Sum.elim_inr]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply DoubleSix.Bear.sum_mono
    intro r _
    apply monotone_fold
    intro l
    unfold pay
    cases l.target with
    | inl => exact le_rfl
    | inr x => exact h x

theorem sum_gap (f g p : Roll → ℝ) (l : List Roll) (m : ℝ)
    (h : ∀ r ∈ l, |f r-g r| ≤ m*p r) :
    |(l.map f).sum - (l.map g).sum| ≤ m*(l.map p).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have line := abs_le.mp (h a List.mem_cons_self)
    have tail := abs_le.mp (ih fun r hr => h _ (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons,List.sum_cons]
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [Fintype S]

theorem dependence (g : Game G) (u v : S → ℝ) (n : ℕ) (s : S) :
    ∃ p, Survival n (G.board s) p ∧
      |(T G g)^[n] u s - (T G g)^[n] v s| ≤ dist u v * p := by
  induction n generalizing s with
  | zero =>
    refine ⟨1,.cutoff (G.live s),?_⟩
    rw [mul_one,← Real.dist_eq]
    exact dist_le_pi_dist u v s
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    let U := (T G g)^[n] u
    let V := (T G g)^[n] v
    obtain ⟨plan,h⟩ := witness (post G U) (post G V) (g s)
    rcases plan with z|policy
    · refine ⟨0,.out _ _,h.trans ?_⟩
      simp [post]
    let a (r : Roll) := Classical.choose (witness (pay G U) (pay G V) (policy r))
    let f (r : Roll) := fold (pay G U) (policy r)
    let j (r : Roll) := fold (pay G V) (policy r)
    have branches (r : Roll) : ∃ p, Survival n (a r).play.2.swap p ∧
        |f r-j r| ≤ dist u v * p := by
      have w : |f r-j r| ≤ |pay G U (a r) - pay G V (a r)| :=
        Classical.choose_spec (witness _ _ _)
      unfold pay at w
      cases eq : (a r).target with
      | inl z =>
        refine ⟨0,.out _ _,w.trans ?_⟩
        simp [eq]
      | inr t =>
        obtain ⟨p,hp,le⟩ := ih t
        rw [(a r).follows t eq] at hp
        rw [eq] at w
        exact ⟨p,hp,w.trans le⟩
    let p (r : Roll) := Classical.choose (branches r)
    refine ⟨_,.turn (G.live s) p (fun r => (a r).play) (fun r => (a r).legal)
      (fun r _ => (Classical.choose_spec (branches r)).1),h.trans ?_⟩
    change |(rolls.map f).sum/36 - (rolls.map j).sum/36| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<36),← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (sum_gap f j p rolls (dist u v) fun r _ => (Classical.choose_spec (branches r)).2)
      (by norm_num)

theorem contraction (g : Game G) :
    ContractingWith (⟨rho,rho_range.1⟩ : NNReal) ((T G g)^[2651]) := by
  refine ⟨NNReal.coe_lt_one.mp rho_range.2, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  apply (dist_pi_le_iff (mul_nonneg rho_range.1 dist_nonneg)).mpr
  intro s
  obtain ⟨p,hp,le⟩ := dependence G g u v 2651 s
  have upper := uniform_tail 1 _ p (G.valid s) (G.unlocked s) (by simpa using hp)
  rw [pow_one] at upper
  rw [Real.dist_eq,mul_comm rho]
  exact le.trans (mul_le_mul_of_nonneg_left upper dist_nonneg)

theorem unique (g : Game G) : ∃! u, T G g u = u :=
  Stochastic.unique_value (contraction G g)

#print axioms contraction
#print axioms unique
end DoubleSix.Arena
