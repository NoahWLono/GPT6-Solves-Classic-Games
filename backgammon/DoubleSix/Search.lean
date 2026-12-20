import DoubleSix.Circuit
import DoubleSix.Enumerate

/-! A finite certificate and total search for the least fixed point.
The iteration count witnesses coverage of the test vector. Enumeration
is deliberately elementary and is not a practical solver for large S. -/
namespace DoubleSix.Search
open DoubleSix.Piecewise Filter Topology Function Set
variable {S : Type} (p : S → Expr S)

def step (x : S → ℚ) (s : S) := Piecewise.read x (p s)
noncomputable def op (x : S → ℝ) (s : S) := value x (p s)
def horizon (n : ℕ) := (step p)^[n] (fun _ => -3)

theorem exact_step (x : S → ℚ) : cast (step p x) = op p (cast x) :=
  funext fun s => agree x (p s)

theorem exact_horizon (n : ℕ) :
    cast (horizon p n) = (op p)^[n] (fun _ => -3) := by
  induction n with
  | zero => funext s; simp [Piecewise.cast,horizon]
  | succ n ih =>
    unfold horizon at *
    rw [iterate_succ_apply',iterate_succ_apply',exact_step,ih]

structure Model (a : S → ℝ) : Prop where
  mono : Monotone (op p)
  lower : (fun _ => -4) ≤ op p (fun _ => -4)
  start : (fun _ => -3) ≤ a
  least : IsLeast {x | op p x = x} a
  rational : ∀ s, Rational.RatValue (a s)
  conv : Tendsto (fun n => (op p)^[n] (fun _ => -3)) atTop (𝓝 a)

structure Proof (S : Type) where
  x : S → ℚ
  w : S → ℚ
  n : ℕ

def verify (keys : List S) (c : Proof S) : Bool :=
  keys.all fun s => test c.x c.w (p s) &&
    decide (step p c.x s = c.x s ∧ c.w s < c.x s ∧ c.w s < step p c.w s ∧
      c.w s ≤ horizon p c.n s)

def Valid (c : Proof S) :=
  ∀ s, Safe (cast c.x) (cast c.w) (p s) ∧ op p (cast c.x) s = cast c.x s ∧
    cast c.w s < cast c.x s ∧ cast c.w s < op p (cast c.w) s ∧
    cast c.w s ≤ (op p)^[c.n] (fun _ => -3) s

variable (keys : List S) (covers : ∀ s, s ∈ keys)
include covers in
theorem check (c : Proof S) : verify p keys c = true ↔ Valid p c := by
  simp only [verify,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,test_iff,
    Valid,← exact_horizon,← exact_step]
  simp only [Piecewise.cast,Rat.cast_inj,Rat.cast_lt,Rat.cast_le]
  exact ⟨fun h s => h s (covers s),fun h s _ => h s⟩

variable [Fintype S] {a : S → ℝ} (h : Model p a)
include covers h in
theorem sound (c : Proof S) (yes : verify p keys c = true) : cast c.x = a := by
  have ok := (check p keys covers c).mp yes
  have f : op p (cast c.x) = cast c.x := funext fun s => (ok s).2.1
  apply le_antisymm _ (h.least.2 f)
  apply Segment.compare h.mono h.least.1 f (w:=cast c.w)
    (fun s => (ok s).2.2.1) (fun s => (ok s).2.2.2.1)
  · have eq : (op p)^[c.n] a = a := IsFixedPt.iterate h.least.1 c.n
    exact le_trans (fun s => (ok s).2.2.2.2) (((h.mono.iterate c.n) h.start).trans eq.le)
  · exact fun t ht lt => funext fun s => affine _ _ _ (ok s).1 t ht lt

include covers h in
theorem complete : ∃ c, verify p keys c = true := by
  have con : Continuous (op p) := continuous_pi fun s => cont (p s)
  have lo (s : S) : (-4:ℝ) < a s := lt_of_lt_of_le (by norm_num : (-4:ℝ) < -3) (h.start s)
  have near : ∀ᶠ v in 𝓝 a, ∀ s, Safe a v (p s) :=
    eventually_all.mpr fun s => Piecewise.near _ _
  obtain ⟨w,safe,gap⟩ := Strict.witness h.mono con lo h.lower h.least near
  have small : ∀ᶠ n in atTop, ∀ s, cast w s < (op p)^[n] (fun _ => -3) s :=
    eventually_all.mpr fun s =>
      tendsto_const_nhds.eventually_lt (tendsto_pi_nhds.mp h.conv s) (gap s).1
  obtain ⟨n,hn⟩ := small.exists
  choose x hx using h.rational
  have eq : cast x = a := funext hx
  refine ⟨⟨x,w,n⟩,(check p keys covers _).mpr ?_⟩
  unfold Valid
  dsimp only
  rw [eq]
  exact fun s => ⟨safe s,congrFun h.least.1 s,(gap s).1,(gap s).2,(hn s).le⟩

variable [DecidableEq S]
def decode (n : ℕ) : Proof S :=
  ⟨Enumerate.fromCode keys n.unpair.1,Enumerate.fromCode keys n.unpair.2.unpair.1,n.unpair.2.unpair.2⟩

include covers h in
theorem succeeds : ∃ n, verify p keys (decode keys n) = true := by
  obtain ⟨⟨x,w,n⟩,ok⟩ := complete p keys covers h
  obtain ⟨i,hi⟩ := Enumerate.encode_all keys covers x
  obtain ⟨j,hj⟩ := Enumerate.encode_all keys covers w
  exact ⟨Nat.pair i (Nat.pair j n),by simpa [decode,hi,hj] using ok⟩

def solve (covers : ∀ s, s ∈ keys) (h : Model p a) :=
  decode keys (Nat.find (succeeds p keys covers h))

include covers h in
theorem accepts : verify p keys (solve p keys covers h) = true :=
  Nat.find_spec (succeeds p keys covers h)

include covers h in
theorem solve_eq : cast (solve p keys covers h).x = a :=
  sound p keys covers h _ (accepts p keys covers h)

#print axioms sound
#print axioms complete
#print axioms solve_eq
end DoubleSix.Search
