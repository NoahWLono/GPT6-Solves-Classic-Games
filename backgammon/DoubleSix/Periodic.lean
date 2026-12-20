import DoubleSix.Delay

/-! A companion recurrence with awards 1, 2, 3, 4, 6 admits only
these periods on its compact positive limit set. -/
namespace DoubleSix.Orbit
open Filter Function Topology Set BitCycle
namespace Delayed

variable {m : Motion} {p : V}

noncomputable def code (m : Motion) (p : V) (n : ℕ) := m.mark (m.f^[n] p)

theorem convert_marks (j k s i mask : ℕ) (low : i ≤ s) (bit : mask.testBit i = true)
    (x : m.mark (m.f^[s-i] (m.f^[j] p)) = true)
    (y : m.mark (m.f^[s-i] (m.f^[k] p)) = false) : Sep (code m p) (j+s) (k+s) mask := by
  refine ⟨i,by omega,by omega,bit,?_,?_⟩
  · rw [code,show j+s-i = s-i+j by omega,iterate_add_apply]; exact x
  rw [code,show k+s-i = s-i+k by omega,iterate_add_apply]; exact y

variable (g : Delayed m)
include g

theorem apart_at (hp : p ∈ m.hull) (j k : ℕ) (ne : m.f^[j] p ≠ m.f^[k] p) :
    Sep (code m p) (j+5) (k+5) 63 ∧ Sep (code m p) (j+7) (k+7) 189 := by
  obtain ⟨⟨a,u,b,c,d⟩,⟨e,v,f,h,i⟩⟩ :=
    g.witnesses (m.invariant hp j) (m.invariant hp k) ne
  exact ⟨convert_marks j k 5 a 63 u b c d,convert_marks j k 7 e 189 v f h i⟩

theorem period (hp : p ∈ m.hull) : ∃ d ∈ delays, m.f^[d] p = p := by
  by_contra! bad
  have apart (d) (hd : d ∈ delays) (n) :
      Both (code m p) (n+5) (n+5+d) 63 ∧ Both (code m p) (n+7) (n+7+d) 189 := by
    have diff : m.f^[n] p ≠ m.f^[n+d] p := by
      rw [iterate_add_apply]
      exact fun h => bad d hd (m.cancel (m.invariant hp d) hp n h.symm)
    obtain ⟨a,b⟩ := g.apart_at hp n (n+d) diff
    obtain ⟨c,e⟩ := g.apart_at hp (n+d) n (Ne.symm diff)
    rw [show n+5+d = n+d+5 by omega,show n+7+d = n+d+7 by omega]
    exact ⟨⟨a,c⟩,⟨b,e⟩⟩
  exact two_masks (w:=code m p) (fun d h n => (apart d h n).1) (fun d h n => (apart d h n).2)

#print axioms period
end Delayed

namespace Motion
open TopologicalSpace.FirstCountableTopology (tendsto_subseq)
variable (m : Motion)

theorem path_shift {n : ℕ} (j : ℕ) : m.path (n+j) = m.f^[j] (m.path n) := by
  rw [Nat.add_comm,path,path,iterate_add_apply]

theorem cycles {z : V} {d : ℕ} (per : m.f^[d] z = z) (i : ℕ) : m.f^[d*i] z = z := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,iterate_add_apply,per,ih]

theorem approach_cycle {d : ℕ} {z : V} (hz : z ∈ m.hull)
    (per : m.f^[d] z = z)
    (cluster : MapClusterPt z atTop (fun n => m.path (d*n))) :
    Tendsto (fun n => m.path (d*n)) atTop (𝓝 z) := by
  obtain ⟨φ,mono,h⟩ := tendsto_subseq cluster
  have p := m.safe hz
  have a := limit h (tendsto_const_nhds (x:=z)) p
  have b := limit (tendsto_const_nhds (x:=z)) h p
  rw [self p] at a b
  have step (i n) (l : φ i ≤ n) :
      ratio (m.path (d*n)) z ≤ ratio (m.path (d*φ i)) z ∧
      ratio z (m.path (d*n)) ≤ ratio z (m.path (d*φ i)) := by
    have act : m.f^[d*(n-φ i)] (m.path (d*φ i)) = m.path (d*n) := by
      rw [← m.path_shift,← Nat.left_distrib,Nat.add_sub_of_le l]
    have r := m.shrink (m.in_box (d*φ i)) (m.subset hz) (d*(n-φ i))
    have s := m.shrink (m.subset hz) (m.in_box (d*φ i)) (d*(n-φ i))
    rw [act,m.cycles per] at r s
    exact ⟨r,s⟩
  let r := fun n => Nat.findGreatest (fun j => φ j ≤ n) n
  have rle (n) (u : φ 0 ≤ n) : φ (r n) ≤ n :=
    Nat.findGreatest_spec (P:=fun j => φ j ≤ n) (Nat.zero_le n) u
  have rt : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (φ k)] with n hn
    exact Nat.le_findGreatest (le_trans (mono.id_le k) hn) hn
  have left (n) : ratio (m.path (d*n)) z ≤
      (if φ 0 ≤ n then ratio (m.path (d*φ (r n))) z else ratio (m.path (d*n)) z) := by
    split
    · exact (step _ _ (rle _ (by assumption))).1
    · exact le_rfl
  have right (n) : ratio z (m.path (d*n)) ≤
      (if φ 0 ≤ n then ratio z (m.path (d*φ (r n))) else ratio z (m.path (d*n))) := by
    split
    · exact (step _ _ (rle _ (by assumption))).2
    · exact le_rfl
  refine approach p (fun i => m.inside (m.in_box _)) ?_ ?_ left right
  · apply (a.comp rt).congr'
    filter_upwards [eventually_ge_atTop (φ 0)] with n hn
    exact (if_pos hn).symm
  · apply (b.comp rt).congr'
    filter_upwards [eventually_ge_atTop (φ 0)] with n hn
    exact (if_pos hn).symm

end Motion

/-- All phases converge. Only the five actual award lags are needed. -/
theorem Delayed.convergence {m : Motion} (g : Delayed m) :
    ∃ d ∈ delays, ∃ z ∈ m.hull, m.f^[d] z = z ∧
      ∀ i, Tendsto (fun n => m.path (d*n+i)) atTop (𝓝 (m.f^[i] z)) := by
  obtain ⟨p,hp⟩ := m.nonempty
  obtain ⟨d,hd,fix⟩ := g.period hp
  have pos : 0 < d := by
    simp only [delays,List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  obtain ⟨z,_,φ,hφ,h⟩ := m.compact.tendsto_subseq (fun n => m.in_box (d*n))
  have c : MapClusterPt z atTop (fun n => m.path (d*n)) :=
    MapClusterPt.of_comp hφ.tendsto_atTop h.mapClusterPt
  have a : StrictMono (fun n => d*n) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h pos
  have hz : z ∈ m.hull := MapClusterPt.of_comp a.tendsto_atTop c
  have eq : m.f^[d] z = z := by
    have r := m.regular hz hp d
    rw [fix,self (m.safe hp)] at r
    by_contra ne
    exact (not_le.mpr (m.incomparable hz (m.invariant hz d) (Ne.symm ne))) r.le
  refine ⟨d,hd,z,hz,eq,fun i => ?_⟩
  simp only [m.path_shift i]
  exact m.transport (fun n => m.in_box _) (m.subset hz) (m.approach_cycle hz eq c) i

#print axioms Delayed.convergence
end DoubleSix.Orbit
