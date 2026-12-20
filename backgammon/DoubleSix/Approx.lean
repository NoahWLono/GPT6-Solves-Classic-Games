import DoubleSix.History

namespace DoubleSix.Arena
open DoubleSix.Rules
open Filter Function Topology
variable {S : Type} (G : Layout S) (g : Game G) [Fintype S]

/-- A posteriori security for barriers. The two greedy selectors use
different continuations and may operate at every decision history. -/
theorem bracket_security {l u : S → ℝ} (lo : l ≤ T G g l) (hi : T G g u ≤ u) (s : S) :
    let p := optimal G l true
    let q := optimal G u false
    (∀ y, LimitReward G g (fun a _ => a=p) s y → l s ≤ y) ∧
    (∀ y, LimitReward G g (fun _ b => b=q) s y → y ≤ u s) := by
  intro p q
  constructor
  · intro y h
    have step (a b : Policy G) (e : a=p) (t : S) :
        (1:ℝ) * l t ≤ 1 * T G (pairGame G g a b) l t := by
      subst a
      rw [one_mul,one_mul]
      exact (lo t).trans ((pick_high (post G l) (b.pre t) (g t)).trans
        (post_high G l b t _))
    simpa using security_limit G g _ step h
  · intro y h
    have step (a b : Policy G) (e : b=q) (t : S) :
        (-1:ℝ) * u t ≤ -1 * T G (pairGame G g a b) u t := by
      subst b
      rw [neg_one_mul,neg_one_mul,neg_le_neg_iff]
      exact ((post_low G u a t _).trans
        (pick_low (post G u) (a.pre t) (g t))).trans (hi t)
    simpa using security_limit G g _ step h

def Bracket (l u : S → ℝ) (ε : ℝ) : Prop :=
  l ≤ T G g l ∧ T G g u ≤ u ∧ ∀ s, u s - l s ≤ ε

theorem certified {l u : S → ℝ} {ε : ℝ} (cert : Bracket G g l u ε) (s : S) :
    let p := optimal G l true
    let q := optimal G u false
    l s ≤ value G g s ∧ value G g s ≤ u s ∧
    (∀ y, LimitReward G g (fun a _ => a=p) s y → value G g s - ε ≤ y) ∧
    (∀ y, LimitReward G g (fun _ b => b=q) s y → y ≤ value G g s + ε) := by
  intro p q
  obtain ⟨low,high,width⟩ := cert
  obtain ⟨left,right⟩ := enclose G g l u low high
  obtain ⟨pl,ql⟩ := bracket_security G g low high s
  exact ⟨left s,right s, fun y h => by linarith [right s,pl y h,width s],
    fun y h => by linarith [left s,ql y h,width s]⟩

omit [Fintype S] in
theorem preserved {l u : S → ℝ} (lo : l ≤ T G g l) (hi : T G g u ≤ u) (n : ℕ) :
    (T G g)^[n] l ≤ T G g ((T G g)^[n] l) ∧
    T G g ((T G g)^[n] u) ≤ (T G g)^[n] u := by
  induction n with
  | zero => exact ⟨lo,hi⟩
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ⟨mono G g ih.1,mono G g ih.2⟩

theorem block_certificate {l u : S → ℝ} (lo : l ≤ T G g l) (hi : T G g u ≤ u) (k : ℕ) :
    Bracket G g ((T G g)^[2651*k] l) ((T G g)^[2651*k] u) (dist u l * rho^k) := by
  obtain ⟨left,right⟩ := preserved G g lo hi (2651*k)
  refine ⟨left,right,fun s => ?_⟩
  obtain ⟨p,surv,le⟩ := dependence G g u l (2651*k) s
  exact (le_abs_self _).trans (le.trans (mul_le_mul_of_nonneg_left
    (uniform_tail k _ _ (G.valid s) (G.unlocked s) surv) dist_nonneg))

theorem finite_certificate {l u : S → ℝ} (lo : l ≤ T G g l) (hi : T G g u ≤ u)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, Bracket G g ((T G g)^[n] l) ((T G g)^[n] u) ε := by
  have conv := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_range.1 rho_range.2).const_mul (dist u l)
  rw [mul_zero] at conv
  obtain ⟨k,small⟩ := (conv.eventually (gt_mem_nhds pos)).exists
  obtain ⟨le,ge,width⟩ := block_certificate G g lo hi k
  exact ⟨2651*k,le,ge,fun s => (width s).trans (le_of_lt small)⟩

#print axioms certified
#print axioms finite_certificate
end DoubleSix.Arena
