import DoubleSix.ParallelHome

/-! Decode the row equality into one scalar equation for each opponent. -/
namespace DoubleSix.Endgame.Sheet
open DoubleSix.Rules DoubleSix.Lanes
open DoubleSix.Bear (rolls)
variable {w : Sheet} {i j : Nat}

theorem vector_sum (h : w.Columns) (e : w.Legal i) :
    w.vector i = pack (w.b+1) w.n (w.field false i) ∧
      ∀ j < w.n, w.field false i j ≤ 36*(2*w.q) := by
  suffices aux : ∀ l : List Roll, (∀ r ∈ l, r ∈ rolls) →
      (l.map (fun r => w.choose (w.menu i r))).sum =
        pack (w.b+1) w.n (fun j => (l.map (fun r => w.cell false (w.menu i r) j)).sum) ∧
      ∀ j < w.n, (l.map (fun r => w.cell false (w.menu i r) j)).sum ≤ l.length*(2*w.q) by
    simpa only [vector,field,Bear.mass.1] using aux rolls (fun _ t => t)
  intro l
  induction l with
  | nil =>
    intro _
    simp [zero]
  | cons r l ih =>
    intro tre
    obtain ⟨a,v⟩ := ih (fun z m => tre z (List.mem_cons_of_mem _ m))
    obtain ⟨b,u⟩ := h.join (e r (tre r List.mem_cons_self)).2
    simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,b,a,add]
    exact ⟨trivial,fun j hj => by rw [Nat.add_comm _ (2*w.q)]; exact Nat.add_le_add (u j hj) (v j hj)⟩

theorem decisive (h : w.Columns) (e : w.Legal i) (g : w.Flat i) (hj : j < w.n) :
    w.field false i j = 36 * w.single i (j+1) := by
  obtain ⟨a,u⟩ := vector_sum h e
  have x : Small (w.b+1) w.n (w.field false i) :=
    Small.next fun l hl => (u l hl).trans_lt h.2.1
  have y : Small (w.b+1) w.n (fun l => 36*w.single i (l+1)) :=
    Small.next fun _ _ => (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt h.2.1
  rw [g,slice,scale] at a
  exact (unpack x hj).symm.trans ((congrArg (fun z => get (w.b+1) z j) a.symm).trans (unpack y hj))

#print axioms decisive
end DoubleSix.Endgame.Sheet
