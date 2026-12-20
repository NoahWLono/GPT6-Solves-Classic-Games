import DoubleSix.HomeAll

/-! Match probabilities of every legal move, including the trailer after
declining to double. Two stored fields suffice for all checker decisions. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena DoubleSix.Post
open DoubleSix.Bear (rolls)
variable {w : Book} {n i j k e : Nat} {p clip : Bool} {b : Position} {r : Roll}

theorem Home.off {s : Side} (x : Home n s) (l : s.length = 15) (u : n < 15) :
    0 ∈ s := by
  by_contra a
  have z : thin s = s := by
    apply List.filter_eq_self.mpr
    exact fun d hd => decide_eq_true (Nat.pos_of_ne_zero (fun f => a (f ▸ hd)))
  have v := x.2
  rw [z,l] at v
  omega

theorem Home.both (x : Home n b.val.1) (y : Home n b.val.2) (u : n < 15) :
    Late.Off b.val :=
  ⟨x.off b.property.1.1 u,y.off b.property.1.2.1 u⟩

namespace Book

/-- Price to the roller in units of one over twice h. Center is true
when no double has been accepted, p is true for the leader. -/
def bid (w : Book) (p center : Bool) (j k : Nat) : ℤ :=
  if center && !p then
    if k=0 then w.h else 2*(w.h:ℤ)-w.lead j k
  else w.amount center j k

noncomputable def chance (pos : 0 < e) (b : Position) (p clip : Bool) (r : Roll)
    (m : Plays (node pos b p clip) r) : ℝ :=
  (1 + sign p * pay _ (matchValue e score)
    (next (gameTerms e) (node pos b p clip) (flag pos clip) r m))/2

theorem price_move (pos : 0 < e) (good : w.Check) (known : w.known i j)
    (v : At w.toChart b i j) (dr : r ∈ rolls)
    (m : Plays (node pos b p clip) r) (hk : k ∈ w.menu i r)
    (rep : Repr w.toChart m.val.2.1 k) :
    chance pos b p clip r m = (w.bid p clip j k : ℝ)/(2*w.h) := by
  have nz : (w.h:ℝ) ≠ 0 := (Nat.cast_pos.mpr good.pos).ne'
  have a := (good.values _ _ known).1 r dr k hk
  unfold chance
  by_cases ok : clip = true → p = true
  · have f : (clip && !p) = false := by cases clip <;> cases p <;> simp_all
    rw [leaf pos good v dr ok m rep a (fun z t _ ne => sound pos good (a.resolve_left ne) t)]
    rw [bid,f,if_neg (by decide),mark]
    push_cast
    cases p <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring_nf <;> simp
  push_neg at ok
  obtain ⟨rfl,h⟩ := ok
  have : p = false := Bool.eq_false_iff.mpr h
  subst p
  by_cases fin : finished m.val.2.swap
  · have hz := (done rep).mp fin
    have off := Late.off_turn v.off (tr:=m.val.1) (z:=m.val.2) m.property
    simp only [next,fin,dif_pos,pay,Sum.elim_inl,id,node,flag,if_true,centered e false _ off,
      sign,Bool.false_eq_true,if_false,bid,Bool.not_false,Bool.true_and,hz]
    push_cast
    field_simp
  have ne : k ≠ 0 := mt (done rep).mpr fin
  obtain ⟨u,_⟩ := shift (s:=node pos b false true) v dr rep fin
  have val := (sound pos good (a.resolve_left ne) u).2
  simp only [next,dif_neg fin,pay,Sum.elim_inr]
  change (1 + sign false * matchValue e score (child m fin,true,none))/2 = _
  rw [val,mark,bid,if_pos (by decide),if_neg ne]
  push_cast
  simp only [sign,Bool.false_eq_true,if_false,if_true]
  field_simp
  ring

/-- Global optimality at the move gate is exactly the integer maximization
on its finite menu. The other direction includes every tied action. -/
theorem optimal (pos : 0 < e) (good : w.Check) (known : w.known i j)
    (v : At w.toChart b i j) (dr : r ∈ rolls)
    (m : Plays (node pos b p clip) r) (hk : k ∈ w.menu i r)
    (rep : Repr w.toChart m.val.2.1 k) :
    (∀ m', chance pos b p clip r m' ≤ chance pos b p clip r m) ↔
      ∀ l ∈ w.menu i r, w.bid p clip j l ≤ w.bid p clip j k := by
  have moves := good.moves i known.1 r dr
  have unit : (0:ℝ) < 2*w.h := mul_pos (by norm_num) (Nat.cast_pos.mpr good.pos)
  have pivot := price_move pos good known v dr m hk rep
  constructor
  · intro f l hl
    obtain ⟨a,t⟩ := backward (s:=node pos b p clip) v dr moves hl
    have h := f a
    rw [price_move pos good known v dr a hl t,pivot,div_le_div_iff_of_pos_right unit] at h
    exact_mod_cast h
  intro f a
  obtain ⟨l,hl,t⟩ := forward (s:=node pos b p clip) v dr moves a
  rw [price_move pos good known v dr a hl t,pivot,div_le_div_iff_of_pos_right unit]
  exact_mod_cast f l hl

theorem at_center (pos : 0 < e) (good : w.Check) (known : w.known i j)
    (v : At w.toChart b i j) :
    (1 + matchValue e score (b,false,none))/2 =
      (min w.h (w.win i j) : ℕ) / (2*(w.h:ℝ)) := by
  have nz : (w.h:ℝ) ≠ 0 := (Nat.cast_pos.mpr good.pos).ne'
  rw [always_double pos _ v.off,(sound pos good known v).1 false,mark]
  simp only [sign,Bool.false_eq_true,if_false,one_mul]
  rcases le_total w.h (w.win i j) with h|h
  · have f : (w.h:ℝ) ≤ w.win i j := by exact_mod_cast h
    rw [min_eq_left (div_nonneg (sub_nonneg.mpr f) (Nat.cast_nonneg _)),min_eq_left h]
    field_simp
  have f : (w.win i j:ℝ) ≤ w.h := by exact_mod_cast h
  rw [min_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr f) (Nat.cast_nonneg _)),
    min_eq_right h]
  field_simp
  ring_nf
  simp

#print axioms at_center
#print axioms optimal
end Book
end DoubleSix.Endgame
