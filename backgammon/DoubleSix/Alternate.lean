import DoubleSix.OwnedRange

/-! Store only one endpoint at each node. In permanent player signs it is
the lower bound when the roller equals p and the upper otherwise. Flip
p after each sweep. This does not assume an antisymmetric solution. -/
namespace DoubleSix.Owned
open DoubleSix.Rules DoubleSix.Unlimited DoubleSix.Arena DoubleSix.Full
open DoubleSix.Executable (terms)
open DoubleSix.Bear (rolls sum_mono)

variable {k : ℕ} {j p : Bool} {x y : Node → ℝ}

def RowLE (k : ℕ) (p : Bool) (x y : Node → ℝ) :=
  ∀ v : Position, Tray k v.val → ∀ i, x (v,p,some i) ≤ y (v,p,some i)

theorem RowLE.trans {w : Node → ℝ} (h : RowLE k p x y) (t : RowLE k p y w) :
    RowLE k p x w := fun v a i => (h v a i).trans (t v a i)

theorem RowLE.roll (h : RowLE k p x y) (j : Bool) : RowLE k (!p) (R j x) (R j y) := by
  intro v a i
  let r := terms (unitRoll j)
  let s : Node := (v,!p,some i)
  change (rolls.map (fun z => fold (pay _ x) (choices r s (some i) z))).sum / 36 ≤
    (rolls.map (fun z => fold (pay _ y) (choices r s (some i) z))).sum / 36
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro z _
  refine le_trans ?_ (one_mul _).le
  apply Transport.tree_le (!p) _ _ (next r s (some i) z) (next r s (some i) z)
    (by norm_num : (0:ℝ) ≤ 1)
  intro m
  have ok := preserve a (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases e : finished m.val.2.swap
  · simp only [next,e,dif_pos,pay,Sum.elim_inl,id,one_mul,le_refl]
  · simp only [next,dif_neg e,pay,Sum.elim_inr,one_mul,s,Bool.not_not]
    exact h _ ⟨ok.2,ok.1⟩ i

theorem RowLE.cube (h : RowLE k p x y) (j : Bool) : RowLE k (!p) (F j x) (F j y) := by
  intro v a i
  have g := h.roll j v a
  have g2 := mul_le_mul_of_nonneg_left (g (!(!p))) (by norm_num : (0:ℝ) ≤ 2)
  unfold F
  split
  · split
    · exact min_le_min (g i) (max_le_max le_rfl g2)
    · exact max_le_max (g i) (min_le_min le_rfl g2)
  · exact g i

def Tracks (k : ℕ) (p : Bool) (l u x : Node → ℝ) :=
  RowLE k p x l ∧ RowLE k (!p) u x

def Directed (k : ℕ) (j p : Bool) (x y : Node → ℝ) :=
  Tracks k (!p) (F j x) (F j x) y

theorem advance {l u : Node → ℝ} (h : Tracks k p l u x) (g : Directed k j p x y) :
    Tracks k (!p) (F j l) (F j u) y :=
  ⟨g.1.trans (h.1.cube j), (h.2.cube j).trans g.2⟩

def phase : ℕ → Bool
  | 0 => false
  | n+1 => !(phase n)

noncomputable def start (k : ℕ) (s : Node) := if s.2.1 then limit k else -limit k

theorem full {z : ℕ → Node → ℝ} (seed : z 0 = start k)
    (valid : ∀ n, Directed k j (phase n) (z n) (z (n+1))) {l u : Node → ℝ}
    (low : RowLE k false (fun _ => -limit k) l) (high : RowLE k true u (fun _ => limit k))
    (n : ℕ) : Tracks k (phase n) ((F j)^[n] l) ((F j)^[n] u) (z n) := by
  induction n with
  | zero => rw [seed]; exact ⟨low,high⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', phase]
    exact advance ih (valid n)

theorem encloses {z : ℕ → Node → ℝ} (seed : z 0 = start k)
    (valid : ∀ n, Directed k j (phase n) (z n) (z (n+1))) (fx : F j x = x)
    (n : ℕ) : Tracks k (phase n) x x (z n) := by
  have h := full seed valid (l:=x) (u:=x) (fun v t i => (bounds fx v t false i).1)
    (fun v t i => (bounds fx v t true i).2) n
  have eq : (F j)^[n] x = x := Function.IsFixedPt.iterate fx n
  rwa [eq] at h

theorem consecutive {z : ℕ → Node → ℝ} (seed : z 0 = start k)
    (valid : ∀ n, Directed k j (phase n) (z n) (z (n+1))) (fx : F j x = x)
    (n : ℕ) (v : Position) (a : Tray k v.val) (r i : Bool) :
    let s : Node := (v,r,some i)
    min (z n s) (z (n+1) s) ≤ x s ∧ x s ≤ max (z n s) (z (n+1) s) := by
  have h := encloses seed valid fx n
  have u := encloses seed valid fx (n+1)
  rw [phase] at u
  unfold Tracks at u
  rw [Bool.not_not] at u
  by_cases b : r = phase n
  · subst r
    exact ⟨(min_le_left _ _).trans (h.1 v a i),(u.2 v a i).trans (le_max_right _ _)⟩
  have e : r = !(phase n) := by cases r <;> cases z : phase n <;> simp_all
  subst r
  exact ⟨(min_le_right _ _).trans (u.1 v a i),(h.2 v a i).trans (le_max_left _ _)⟩

#print axioms advance
#print axioms full
#print axioms consecutive
end DoubleSix.Owned
