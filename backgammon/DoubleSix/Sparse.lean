import DoubleSix.Compact

/-! Sparse refinement and the extraction of exactly optimal actions from
inexact values. The proof is independent of the grid or file format. -/
namespace DoubleSix.Sparse
open DoubleSix.Arena DoubleSix.Full DoubleSix.Rules
variable {S : Type} (G : Layout S) (g : Game G)
variable {l u a b : S → ℝ}

/-- In fixed player coordinates, inequalities are inherited without
reevaluation at every unchanged endpoint. -/
theorem refine (lo : l ≤ T G g l) (hi : T G g u ≤ u)
    (la : l ≤ a) (bu : b ≤ u) (left : ∀ s, l s ≠ a s → a s ≤ T G g a s)
    (right : ∀ s, u s ≠ b s → T G g b s ≤ b s) :
    a ≤ T G g a ∧ T G g b ≤ b := by
  constructor
  · intro s
    by_cases e : l s = a s
    · rw [← e]; exact (lo s).trans (mono G g la s)
    exact left s e
  · intro s
    by_cases e : u s = b s
    · rw [← e]; exact (mono G g bu s).trans (hi s)
    exact right s e

theorem exact_rows [Fintype S] (lo : l ≤ T G g l) (hi : T G g u ≤ u)
    (la : l ≤ a) (bu : b ≤ u) (rows : ∀ s, (l s = a s ∧ u s = b s) ∨
      (a s = b s ∧ T G g a s = a s ∧ T G g b s = b s)) :
    a ≤ value G g ∧ value G g ≤ b ∧ ∀ s, a s = b s → value G g s = a s := by
  obtain ⟨al,bu'⟩ := refine G g lo hi la bu
    (fun s ne => ((rows s).resolve_left (fun h => ne h.1)).2.1.ge)
    (fun s ne => ((rows s).resolve_left (fun h => ne h.2)).2.2.le)
  obtain ⟨low,high⟩ := enclose G g a b al bu'
  exact ⟨low,high,fun s e => le_antisymm ((high s).trans e.ge) (low s)⟩

/-- With roller signs the map is order reversing, so endpoints cross. -/
theorem roller_refine (F : (S → ℝ) → S → ℝ) (anti : Antitone F)
    (lo : l ≤ F u) (hi : F l ≤ u) (la : l ≤ a) (bu : b ≤ u)
    (changed : ∀ s, (l s = a s ∧ u s = b s) ∨
      (a s = b s ∧ F b s = a s ∧ F a s = b s)) :
    a ≤ F b ∧ F a ≤ b := by
  constructor
  · intro s
    rcases changed s with ⟨e,_⟩|⟨_,e,_⟩
    · rw [← e]; exact (lo s).trans (anti bu s)
    · exact e.ge
  · intro s
    rcases changed s with ⟨_,e⟩|⟨_,_,e⟩
    · rw [← e]; exact (anti la s).trans (hi s)
    · exact e.le

theorem separates {v : S → ℝ} (low : a ≤ v) (high : v ≤ b)
    {legal : S → Prop} {best : S}
    (h : ∀ z, legal z → z ≠ best → b best ≤ a z) :
    ∀ z, legal z → v best ≤ v z := by
  intro z hz
  by_cases e : z = best
  · exact e ▸ le_rfl
  exact (high best).trans ((h z hz e).trans (low z))

/-- No comparison with an unreached trace is lost, including at a
terminal move. The interval test is made in the opponent's perspective. -/
theorem chosen {C : Type} (r : Terms C) (s : State C) (c : C) (d : Roll)
    (x : State C → ℝ) (w : Plays s d) (L U : Plays s d → ℝ)
    (lo : ∀ t, L t ≤ if s.2.1 then pay _ x (next r s c d t) else -pay _ x (next r s c d t))
    (hi : ∀ t, (if s.2.1 then pay _ x (next r s c d t) else -pay _ x (next r s c d t)) ≤ U t)
    (gap : ∀ t, U w ≤ L t ∨ pay _ x (next r s c d w) = pay _ x (next r s c d t)) :
    fold (pay _ x) (choices r s c d) = pay _ x (next r s c d w) := by
  obtain ⟨⟨t,e⟩,h⟩ := all_actions r s c d (pay _ x)
  rw [e]
  rcases gap t with le|same
  · have l := (hi w).trans (le.trans (lo t))
    have k := h w
    rw [e] at k
    split at l <;> rename_i hp
    · rw [if_pos hp] at k; exact le_antisymm k l
    · rw [if_neg hp] at k; exact le_antisymm (neg_le_neg_iff.mp l) k
  · rw [same]

#print axioms exact_rows
#print axioms roller_refine
#print axioms chosen
end DoubleSix.Sparse
