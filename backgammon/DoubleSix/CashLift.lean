import DoubleSix.CashMap

/-! Correspondence of least prices and of deterministic security
controllers under an ordered relabeling. Memory is unchanged. -/
namespace DoubleSix.Cash.Shape.Quotient
open Filter Topology Function Code
noncomputable section
variable {S X : Type} {e : S → X} {d : X → S} {G : Game S} {H : Game X}
variable (h : Quotient e d G H)
variable {i : Bool} {a : S → ℝ} {b : X → ℝ}

include h in
theorem fiber [Finite S] (ok : Rules G) (least : IsLeast {x | step G i x=x} a)
    (lo : initial ≤ a) (s : S) : a (d (e s)) = a s := by
  have fx : step G i a = a := least.1
  obtain ⟨u,w,f⟩ := Extrema.bounds _ _ _ (increasing G i) (continuous_step G i)
    lo (safe_base ok i) fx.le
  have eq : u = a := le_antisymm (f.ordered.2.1.trans f.ordered.2.2) (least.2 f.lowEq)
  have lim : Tendsto (ordinary G i) atTop (𝓝 a) := by rw [← eq]; exact f.lower
  have right := tendsto_pi_nhds.mp lim s
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp lim (d (e s)))
    (right.congr (fun n => by rw [h.ordinary_eq]; simp only [comp_apply,h.section_eq]))

include h in
theorem least_rep [Finite S] (ok : Rules G) (least : IsLeast {x | step G i x=x} a)
    (lo : initial ≤ a) : IsLeast {x | step H i x=x} (a ∘ d) := by
  have eq : (a ∘ d) ∘ e = a := funext (h.fiber ok least lo)
  have l := h.step_eq i (a ∘ d)
  rw [eq,show step G i a = a from least.1] at l
  constructor
  · change step H i (a ∘ d) = a ∘ d
    funext x
    have p := congrFun l (d x)
    simpa only [comp_apply,h.section_eq] using p.symm
  intro y py x
  have f : step G i (y ∘ e) = y ∘ e := by rw [h.step_eq,show step H i y = y from py]
  have u := least.2 f (d x)
  simpa only [comp_apply,h.section_eq] using u

def expand (h : Quotient e d G H) (w : Witness H i b) :
    Witness G i (b ∘ e) where
  n := w.n
  d := w.d
  v := w.v ∘ e
  pos := w.pos
  low := by rw [h.ordinary_eq];exact fun s => w.low (e s)
  high := by rw [h.ordinary_eq];exact fun s => w.high (e s)
  fixed := by rw [h.step_eq,w.fixed]
  apart := fun s => (gaps e i b w.v _).mp (by rw [h.link]; exact w.apart (e s))
  slack := by rw [h.step_eq];exact fun s => w.slack (e s)

theorem pick_projection (v : X → ℝ) (i : Bool) (t : Tree S) :
    pick i v (project e t) = pick i (v ∘ e) t := by
  cases t <;> simp only [project,pick,amount]

theorem acts (w : Witness H i b) (c : Mode) (t : Tree S) :
    w.actor.pick c (project e t) = (h.expand w).actor.pick c t := by
  rcases c with _|(_|m)
  · exact pick_projection w.v i t
  · rfl
  change pick i (ordinary H i m) (project e t) = pick i (ordinary G i m) t
  rw [pick_projection,h.ordinary_eq]

theorem sees (w : Witness H i b) (c : Mode) (t : Tree S) (p : Bool) :
    w.actor.update c (project e t) p = (h.expand w).actor.update c t p := by
  cases c <;> cases t <;> try rfl
  simp only [Witness.actor,Witness.watch,project,monitor,amount]
  rfl

#print axioms least_rep
#print axioms acts
#print axioms sees
end
end DoubleSix.Cash.Shape.Quotient
