import DoubleSix.ReducedSecurity

namespace DoubleSix.Reduced
open Filter Topology

def Strong (h : Nat) (t : Data) : Prop :=
  ∀ b, legal h b → ∀ s : Bool,
    0 < t.scale s ∧
    (∀ d ∈ rolls, Turn h b d (choose h t s b d) ∧
      ∀ z, Turn h b d z → child h t s (choose h t s b d) ≤ child h t s z) ∧
    (∀ p n x u k, Run h t s p n b x u k → k ≤ t.limit) ∧
    (∀ p (f d k : Nat → ℝ), (∀ n, Run h t s p n b (f n) (d n) (k n)) →
      Tendsto d atTop (𝓝 0)) ∧
    (∀ z, Limit h t s (some true) b z → code h t s b ≤ z) ∧
    (∀ z, Limit h t s (some false) b z → z ≤ code h t s b) ∧
    (∀ p, Limit h t s p b (code h t s b)) ∧
    ∀ z, (∀ p, Limit h t s p b z) → z = code h t s b

theorem strong {h : Nat} {t : Data} (c : certificate h t) : Strong h t := by
  intro b v s
  obtain ⟨lo,hi,f,d,k,run,lim⟩ := saddle c s v
  refine ⟨?_,?_,?_,fun _ _ _ _ a => almost_sure c _ _ _ a,lo,hi,
    fun p => ⟨f,d,k,run p,lim⟩,fun z g => le_antisymm (hi z (g _)) (lo z (g _))⟩
  · cases s
    · exact c.1
    · exact c.2.1
  · intro r hr
    obtain ⟨m,eq⟩ := choice c s v hr
    refine ⟨m,fun z hz => ?_⟩
    rw [eq]
    exact smallest (List.mem_map.mpr ⟨z,(endpoints_iff _ _ _ _).mpr hz,rfl⟩) _
  · intro p n x u k g
    have upper := (stopping c g).2.2.2
    rw [time,if_neg (not_end v)] at upper
    exact upper.trans (Nat.cast_le.mpr (checked c v).2.2.2.1)

theorem priority_order {d e : List Nat} {i j : Nat}
    (hd : 1 ≤ d.headD 0 ∧ d.headD 0 ≤ 2) (he : 1 ≤ e.headD 0 ∧ e.headD 0 ≤ 2) :
    priority e j ≤ priority d i ↔
      j ≤ i ∧ (i=1 → j=1 → e.headD 0 ≤ d.headD 0) := by
  unfold priority; split_ifs <;> omega

theorem face_range {d : Roll} {ds : List Nat} (r : d ∈ rolls) (m : ds ∈ orders d) :
    1 ≤ ds.headD 0 ∧ ds.headD 0 ≤ 2 := by
  have a : ∀ r ∈ rolls, ∀ l ∈ orders r,
      1 ≤ l.headD 0 ∧ l.headD 0 ≤ 2 := by decide +kernel
  exact a _ r _ m

theorem reentry {h d p : Nat} {b : Board} (ok : allowed h b d p) (barred : b.1.2=bar h) :
    p=bar h ∧ (move h b d p).1 = ordered (bar h-d) (other b.1 (bar h)) := by
  rw [ok.2.1 barred]; exact ⟨rfl,rfl⟩

theorem bearing {h d p : Nat} {b : Board} (ok : allowed h b d p) (off : p ≤ d) :
    b.1.2 ≤ h ∧ (p=d ∨ p=b.1.2) ∧
    move h b d p = ((0, other b.1 p), b.2) := by
  have rule := ok.2.2
  rw [if_neg (Nat.not_lt.mpr off)] at rule
  exact ⟨rule.1,rule.2,by simp [move,ordered,Nat.sub_eq_zero_of_le off]⟩

theorem hit {h d p : Nat} {b : Board} (ok : allowed h b d p) (interior : d < p)
    (m : contains b.2 (bar h-(p-d))) :
    other b.2 (bar h-(p-d)) ≠ bar h-(p-d) ∧
    (move h b d p).2 = (other b.2 (bar h-(p-d)),bar h) := by
  have rule := ok.2.2
  rw [if_pos interior] at rule
  constructor
  · unfold other
    split <;> tauto
  · simp only [move,if_pos (And.intro (Nat.sub_pos_of_lt interior) m)]

#print axioms strong
end DoubleSix.Reduced
