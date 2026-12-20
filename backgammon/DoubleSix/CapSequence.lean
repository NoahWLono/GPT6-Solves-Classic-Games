import DoubleSix.CapNest

/-! The two parity subsequences of an owned money game converge to
the two extremal normalized solutions. Convergence is equivalent to
agreement at that coordinate, without any uniqueness hypothesis. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Personal (normalized)
open Filter Topology
noncomputable section

def fromOwned (j : Bool) (s : Node) (i : Bool) (n : ℕ) :=
  bounded (k:=n+1) j s.1 s.2.1 (some (⟨0,by omega⟩,i))

def loc (s : Node) (i : Bool) := node s.1 s.2.1 i

theorem from_eq (j : Bool) (s : Node) (i : Bool) (n : ℕ) :
    fromOwned j s i n = normalized (last i n) j n (loc s i) :=
  personal (c:=some ((⟨0,by omega⟩ : Fin (n+1)),i)) j _ _ rfl (show 1+n=n+1 by omega)

theorem monotone (j : Bool) (s : Node) (i : Bool) (m n : ℕ) (le : m ≤ n)
    (same : last i m = last i n) :
    if last i n then fromOwned j s i n ≤ fromOwned j s i m
    else fromOwned j s i m ≤ fromOwned j s i n := by
  rw [from_eq,from_eq,same]
  cases last i n
  · exact ascending j le _
  exact descending j le _

-- Select the subsequence where q owns the cap.
def index (q i : Bool) (n : ℕ) := 2*n+(if q=i then 0 else 1)

theorem index_last (q i : Bool) (n : ℕ) : last i (index q i n) = q := by
  cases q <;> cases i <;> simp [index,odd,even]

theorem indices (q i : Bool) : Tendsto (index q i) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with n le
  unfold index
  omega

theorem subsequence (j : Bool) (s : Node) (q i : Bool) :
    (fromOwned j s i ∘ index q i) = fun n => normalized q j (index q i n) (loc s i) := by
  funext n
  rw [Function.comp_apply,from_eq,index_last]

theorem ranges (j : Bool) (s : Node) (i : Bool) (n : ℕ) :
    normalized false j n (loc s i) ≤ fromOwned j s i n ∧
    fromOwned j s i n ≤ normalized true j n (loc s i) := by
  obtain ⟨a,_,ha⟩ := normalized_extrema j
  have h := Personal.extremal_bound j ha.lowEq n (loc s i)
  rw [from_eq]
  cases last i n
  · exact ⟨le_rfl,h.1.trans h.2⟩
  exact ⟨h.1.trans h.2,le_rfl⟩

def envelopes (j : Bool) (a b : Node → ℝ) :=
  Extrema.Envelope (F j) (fun _ => -3) (fun _ => 3) a b

theorem limits (j : Bool) :
    ∃ a b, envelopes j a b ∧ ∀ s i,
      Monotone (fromOwned j s i ∘ index false i) ∧
      Antitone (fromOwned j s i ∘ index true i) ∧
      Tendsto (fromOwned j s i ∘ index false i) atTop (𝓝 (a (loc s i))) ∧
      Tendsto (fromOwned j s i ∘ index true i) atTop (𝓝 (b (loc s i))) ∧
      ((∃ z, Tendsto (fromOwned j s i) atTop (𝓝 z)) ↔ a (loc s i) = b (loc s i)) := by
  obtain ⟨a,b,h,ha,hb⟩ := Personal.limits j
  refine ⟨a,b,h,?_⟩
  intro s i
  have inc (q : Bool) : Monotone (index q i) := by
    intro m n le
    unfold index
    omega
  have up := tendsto_pi_nhds.mp ha (loc s i)
  have down := tendsto_pi_nhds.mp hb (loc s i)
  have l : Tendsto (fromOwned j s i ∘ index false i) atTop (𝓝 (a (loc s i))) := by
    rw [subsequence]; exact up.comp (indices _ _)
  have u : Tendsto (fromOwned j s i ∘ index true i) atTop (𝓝 (b (loc s i))) := by
    rw [subsequence]; exact down.comp (indices _ _)
  refine ⟨?_,?_,l,u,?_⟩
  · rw [subsequence]
    exact fun _ _ le => ascending j (inc false le) _
  · rw [subsequence]
    exact fun _ _ le => descending j (inc true le) _
  constructor
  · rintro ⟨z,hz⟩
    exact (tendsto_nhds_unique l (hz.comp (indices false i))).trans
      (tendsto_nhds_unique (hz.comp (indices true i)) u)
  intro eq
  rw [← eq] at down
  exact ⟨_,tendsto_of_tendsto_of_tendsto_of_le_of_le up down
    (fun n => (ranges j s i n).1) (fun n => (ranges j s i n).2)⟩

#print axioms limits
end
end DoubleSix.CapParity
