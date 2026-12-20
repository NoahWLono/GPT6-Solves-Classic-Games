import DoubleSix.Flow

/-! Different histories ending at the same state need not use the same
response. Add their outcomes only after resolving the turn. -/
namespace DoubleSix.Flow
open DoubleSix.Plan DoubleSix.Monitor
variable {S : Type} (policy : S → Plan.Tree S)

inductive Step : Mass S → ℝ → ℝ → Mass S → Prop
  | zero : Step 0 0 0 0
  | single {s u v B} (r : Resolve (policy s) u v B) : Step (one s) u v B
  | plus {A B C D u v f g} (l : Step A u v B) (r : Step C f g D) :
      Step (A+C) (u+f) (v+g) (B+D)
  | times {A u v B} (q : ℝ) (hq : 0 ≤ q) (h : Step A u v B) :
      Step (mul q A) (q*u) (q*v) (mul q B)

def Play (s : S) (A : ℕ → Mass S) (u v : ℕ → ℝ) :=
  A 0 = one s ∧ ∀ n, Step policy (A n) (u n) (v n) (A (n+1))

theorem successor (leg : ∀ s, Legal (policy s)) (A : Mass S) (h : Distribution A) :
    ∃ u v B, Step policy A u v B ∧ Distribution B := by
  induction h with
  | zero => exact ⟨0,0,0,.zero,.zero⟩
  | point s =>
    obtain ⟨u,v,B,g⟩ := possible (policy s)
    exact ⟨u,v,B,.single g,distribution g (leg s)⟩
  | plus _ _ l r =>
    obtain ⟨_,_,_,p,a⟩ := l
    obtain ⟨_,_,_,q,b⟩ := r
    exact ⟨_,_,_,.plus p q,.plus a b⟩
  | times t pos _ ih =>
    obtain ⟨_,_,_,p,a⟩ := ih
    exact ⟨_,_,_,.times t pos p,.times t pos a⟩

theorem nonempty (leg : ∀ s, Legal (policy s)) (s : S) :
    ∃ A u v, Play policy s A u v := by
  let D := {A : Mass S // Distribution A}
  have go (a : D) : ∃ u v, ∃ b : D, Step policy a.val u v b.val := by
    obtain ⟨u,v,b,r,t⟩ := successor policy leg _ a.property
    exact ⟨u,v,⟨b,t⟩,r⟩
  choose plus minus step h using go
  let f (n : ℕ) : D := step^[n] ⟨one s,.point s⟩
  refine ⟨fun n => (f n).val,plus ∘ f,minus ∘ f,rfl,fun n => ?_⟩
  have eq : f (n+1) = step (f n) := Function.iterate_succ_apply' _ _ _
  change Step policy _ _ _ (f (n+1)).val
  rw [eq]
  exact h _

def unit : S → ℝ := fun _ => 1

structure Bounds (x h : S → ℝ) (d C : ℝ) (A : Mass S) (u v : ℝ) (B : Mass S) : Prop where
  mass : 0 ≤ A unit
  nonneg : 0 ≤ A h
  pos : 0 ≤ u
  neg : 0 ≤ v
  exits : u+v ≤ C*A unit
  small : |A x| ≤ 3*A unit
  drift : B h + d*A unit ≤ A h
  value : A x ≤ u-v+B x

variable {x h : S → ℝ} {d C : ℝ}

theorem add {A B D E : Mass S} {u v f g : ℝ}
    (l : Bounds x h d C A u v B) (r : Bounds x h d C D f g E) :
    Bounds x h d C (A+D) (u+f) (v+g) (B+E) := by
  constructor
  · exact add_nonneg l.mass r.mass
  · exact add_nonneg l.nonneg r.nonneg
  · exact add_nonneg l.pos r.pos
  · exact add_nonneg l.neg r.neg
  · simp only [Pi.add_apply,mul_add]; linarith [l.exits,r.exits]
  · simp only [Pi.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add l.small r.small)
  · simp only [Pi.add_apply,mul_add]; linarith [l.drift,r.drift]
  · simp only [Pi.add_apply]; linarith [l.value,r.value]

theorem scale {A B : Mass S} {u v q : ℝ} (p : 0 ≤ q)
    (l : Bounds x h d C A u v B) :
    Bounds x h d C (mul q A) (q*u) (q*v) (mul q B) := by
  constructor
  · exact mul_nonneg p l.mass
  · exact mul_nonneg p l.nonneg
  · exact mul_nonneg p l.pos
  · exact mul_nonneg p l.neg
  · simp only [mul]; linarith [mul_le_mul_of_nonneg_left l.exits p]
  · simp only [mul,abs_mul,abs_of_nonneg p]; linarith [mul_le_mul_of_nonneg_left l.small p]
  · simp only [mul]; linarith [mul_le_mul_of_nonneg_left l.drift p]
  · simp only [mul]; linarith [mul_le_mul_of_nonneg_left l.value p]

theorem bounds (good : Local policy x h) (bd : ∀ s, |x s| ≤ 3)
    (gap : ∀ s, risk h (policy s) + d ≤ h s) (bound : ∀ s, cost (policy s) ≤ C)
    {A u v B} (g : Step policy A u v B) : Bounds x h d C A u v B := by
  induction g with
  | zero => constructor <;> simp
  | @single s u v B r =>
    obtain ⟨pu,pv,ex,guar,lim⟩ := resolve x h r (good.legal s)
    refine ⟨by simp [one,unit],(good.pos s).le,pu,pv,?_,?_,?_,(good.security s).trans guar⟩
    · simpa [one,unit] using ex.trans (bound s)
    · simpa [one,unit] using bd s
    · simp [one,unit]; linarith [gap s]
  | plus _ _ l r => exact add l r
  | times _ p _ a => exact scale p a

#print axioms nonempty
#print axioms bounds
end DoubleSix.Flow
