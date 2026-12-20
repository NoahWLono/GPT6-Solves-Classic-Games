import DoubleSix.CashOpening

/-! The two optimal guarantees, with a matching upper witness for each,
at every ordinary phase including the start of the game. -/
namespace DoubleSix.Cash
open DoubleSix.Unlimited
noncomputable section

namespace Entry
variable {S C D : Type} {G : Game S} {t : Tree S}
def saddle (G : Game S) (t : Tree S) :=
  ∃ (r : ℝ) (X Y : Type) (σ : Actor S X) (τ : Actor S Y) (c : X) (d : Y),
      Security G false σ t c r ∧ Security G true τ t d (-r)

theorem price {r : ℝ} {σ : Actor S C} {τ : Actor S D} {c : C} {d : D}
    (h : Security G false σ t c r) (k : Security G true τ t d (-r)) :
    expected G false σ τ t c d = r := by
  have eq := (h.1 τ d).opposite
  change expected G true τ σ t d c = _ at eq
  exact le_antisymm (neg_le_neg_iff.mp ((k.2 σ c).trans eq.le)) (h.2 τ d)

theorem eq_iff {l r : ℝ} (le : l ≤ r)
    (a : IsGreatest (guarantees G false t) l)
    (b : IsGreatest (guarantees G true t) (-r)) :
    saddle G t ↔ l=r := by
  constructor
  · rintro ⟨x,X,Y,σ,τ,c,d,p,q⟩
    have lo : x ≤ l := a.2 ⟨X,σ,c,p⟩
    have hi : -x ≤ -r := b.2 ⟨Y,τ,d,q⟩
    exact le_antisymm le ((neg_le_neg_iff.mp hi).trans lo)
  intro e
  obtain ⟨X,σ,c,p⟩ := a.1
  obtain ⟨Y,τ,d,q⟩ := b.1
  exact ⟨l,X,Y,σ,τ,c,d,p,by rw [e];exact q⟩

end Entry

namespace Board
variable {j : Bool}

theorem box {a : Node → ℝ} (f : F j a = a) (s : Node) : |a s| ≤ 3 := by
  have k := Personal.extremal_bound j f 0 s
  exact abs_le.mpr ⟨(Personal.finite_bounds false j 0 s).1.trans k.1,
    k.2.trans (Personal.finite_bounds true j 0 s).2⟩

theorem phases (v : Solution j) (t : Tree Node) (p : Phase j t) :
    Entry.Security (table j) false v.maxGuarantee.proof.actor t none (bell false v.low t) ∧
    Entry.Security (table j) true v.minGuarantee.proof.actor t none (-bell false v.high t) ∧
    IsGreatest (Entry.guarantees (table j) false t) (bell false v.low t) ∧
    IsGreatest (Entry.guarantees (table j) true t) (-bell false v.high t) ∧
    (Entry.saddle (table j) t ↔ bell false v.low t = bell false v.high t) := by
  have hi : ∀ s, |(-v.high) s| ≤ 3 := fun s => by
    rw [Pi.neg_apply,abs_neg]
    exact box v.greatest.1 s
  obtain ⟨x,y⟩ := Entry.optimal v.maxGuarantee.proof (certificate j)
    (box v.least.1) t (ready _ p)
  obtain ⟨z,w⟩ := Entry.optimal v.minGuarantee.proof (certificate j) hi t (ready _ p)
  have e : bell true (-v.high) t = -bell false v.high t := exchange false _ t
  rw [e] at z w
  exact ⟨x,z,y,w,Entry.eq_iff (bell_mono false v.order t) y w⟩

theorem all_phases (j : Bool) :
    ∃ a b, IsLeast {x | F j x=x} a ∧ IsGreatest {x | F j x=x} b ∧
      ∃ σ τ : Actor Node Mode, ∀ t, Phase j t →
        Entry.Security (table j) false σ t none (bell false a t) ∧
        Entry.Security (table j) true τ t none (-bell false b t) ∧
        IsGreatest (Entry.guarantees (table j) false t) (bell false a t) ∧
        IsGreatest (Entry.guarantees (table j) true t) (-bell false b t) ∧
        (Entry.saddle (table j) t ↔ bell false a t = bell false b t) := by
  obtain ⟨v⟩ := solution j
  exact ⟨v.low,v.high,v.least,v.greatest,v.maxGuarantee.proof.actor,
    v.minGuarantee.proof.actor,phases v⟩

theorem all_converge (j : Bool) :
    (∀ t, Phase j t → Entry.saddle (table j) t) ↔ CapParity.stableTakes j := by
  obtain ⟨v⟩ := solution j
  rw [← global, v.every]
  constructor
  · intro h
    apply v.every.mp
    intro s
    have p := (phases v _ (.pre s)).2.2.2.2.mp (h _ (.pre s))
    change step _ false _ s = step _ false _ s at p
    rw [v.maxGuarantee.proof.fixed] at p
    have k : step (table j) false v.high = v.high := by
      rw [compiled]; exact v.greatest.1
    rw [k] at p
    exact (v.saddle_iff s).mpr p
  intro u t h
  apply (phases v t h).2.2.2.2.mpr
  rw [u.unique v.least.1 v.greatest.1]

#print axioms all_phases
#print axioms all_converge
end Board
end
end DoubleSix.Cash
