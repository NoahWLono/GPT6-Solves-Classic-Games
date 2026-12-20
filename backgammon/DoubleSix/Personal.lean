import DoubleSix.Transport

/-! Only q promises not to offer at cube exponent k or higher.
If the other player makes the last legal offer at k, its recipient q
owns the resulting cube, so k+1 suffices. Both top labels decode to q. -/
namespace DoubleSix.Personal
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited
open DoubleSix.Executable (terms)
open DoubleSix.Transport (roll formula)

abbrev Levels (k : ℕ) := Capped (k+1)
abbrev ArenaNode (k : ℕ) := State (Levels k)
variable {k : ℕ} (q j : Bool)

def e (c : Levels k) := (decode c).exponent
def owner (c : Levels k) : Rights :=
  if e c < k+1 then (decode c).owner else some q
def actual (c : Levels k) : Cube.Cube := ⟨e c,owner q c⟩
noncomputable def stake (c : Levels k) : ℝ := (Cube.stake (decode c) : ℝ)
def project (s : ArenaNode k) : Node := (s.1,s.2.1,owner q s.2.2)
noncomputable def pull (x : Node → ℝ) (s : ArenaNode k) := stake s.2.2 * x (project q s)

theorem e_bound (c : Levels k) : e c ≤ k+1 := by
  cases c with
  | none => exact Nat.zero_le _
  | some x => exact x.1.isLt

theorem pos (c : Levels k) : 0 < stake c := by
  unfold stake Cube.stake
  positivity

def permit (p : Bool) (c : Levels k) :=
  decide ((owner q c = none ∨ owner q c = some p) ∧ (p ≠ q ∨ e c < k))

theorem permit_exact (p : Bool) (c : Levels k) :
    permit q p c = true ↔
    Cube.Offer (actual q c) p (if p=q then some k else none) none := by
  by_cases h : p=q <;> simp [permit,actual,Cube.Offer,h]

theorem below {p : Bool} {c : Levels k} (h : permit q p c = true) : e c < k+1 := by
  by_contra hx
  simp [permit,owner,hx] at h
  have := h.2.resolve_right (by omega)
  exact this h.1.symm

theorem accepted {p : Bool} {c : Levels k} (h : permit q p c = true) :
    actual q (accept p c) = Cube.take (actual q c) p := by
  have eq := accept_spec p c (below q h)
  have level : e (accept p c) = e c + 1 := congrArg Cube.Cube.exponent eq
  have o : (decode (accept p c)).owner = some (!p) := congrArg Cube.Cube.owner eq
  unfold actual Cube.take
  simp only [level,owner,o]
  split
  · rfl
  · have h' : p ≠ q := ((of_decide_eq_true h).2).resolve_right (by omega)
    cases p <;> cases q <;> first | rfl | contradiction

theorem doubles {p : Bool} {c : Levels k} (h : permit q p c = true) :
    stake (accept p c) = 2 * stake c ∧ owner q (accept p c) = some (!p) := by
  constructor
  · unfold stake
    rw [accept_spec p c (below q h),(Cube.take_valid _ _).2.1]
    push_cast
    rfl
  · exact congrArg Cube.Cube.owner (accepted q h)

noncomputable def money (k : ℕ) : Terms (Levels k) where
  canOffer := permit q
  accepted := accept
  pass p c := stake c * (if p then -1 else 1)
  win p c l := stake c * (terms (unitRoll j)).win p (owner q c) l

theorem rolled (x : Node → ℝ) (b : Position) (p : Bool) (c : Levels k) :
    roll (money q j k) (pull q x) b p c = stake c * R j x (b,p,owner q c) := by
  have h := Transport.scaled (money q j k) (terms (unitRoll j)) (pull q x) x b p
    c (owner q c) (pos c).le (fun _ => rfl) (fun _ _ => rfl)
  exact h

theorem conjugate (x : Node → ℝ) (s : ArenaNode k) :
    T _ (game (money q j k)) (pull q x) s =
      stake s.2.2 * (if s.2.1 = q ∧ k ≤ e s.2.2 then R j x (project q s)
                     else F j x (project q s)) := by
  rcases s with ⟨b,p,c⟩
  rw [formula,rolled]
  change (if permit q p c then
      if p then min _ (max _ _) else max _ (min _ _)
    else _) = _
  by_cases h : permit q p c = true
  · have yes := of_decide_eq_true h
    have cond : ¬(p=q ∧ k ≤ e c) := by
      rcases yes.2 with g | g
      · exact fun e => g e.1
      · exact fun e => Nat.not_le.mpr g e.2
    have ok : mayOffer (b,p,owner q c) := yes.1
    obtain ⟨cost,own⟩ := doubles q h
    simp only [if_pos h,cond,if_false,project,F,if_pos ok,afterTake]
    change (if p then min _ (max (stake c * _) (roll _ _ _ _ (accept p c)))
        else max _ (min (stake c * _) (roll _ _ _ _ (accept p c)))) = _
    rw [rolled,cost,own]
    cases p <;>
      simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
       mul_min_of_nonneg _ _ (pos c).le,mul_max_of_nonneg _ _ (pos c).le]
    all_goals rw [mul_comm (2:ℝ) (stake c),mul_assoc]
  · rw [if_neg h]
    simp only [project]
    split
    · rfl
    · rename_i n
      have no : ¬mayOffer (b,p,owner q c) := by
        intro z
        apply h
        refine decide_eq_true (And.intro z ?_)
        by_cases a : p=q
        · exact Or.inr (Nat.lt_of_not_ge fun l => n ⟨a,l⟩)
        · exact Or.inl a
      simp [F,no]

#print axioms conjugate
end DoubleSix.Personal

namespace DoubleSix.Personal
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited
open DoubleSix.Executable (terms)
open DoubleSix.Transport (roll formula)
open Function
variable {k : ℕ} (q j : Bool)

noncomputable def P (k : ℕ) := T _ (game (money q j k))
noncomputable def V (k : ℕ) := value _ (game (money q j k))

theorem initial (k : ℕ) :
    pull q (k:=k) (fun _ => -3) ≤ P q j k (pull q (fun _ => -3)) ∧
    P q j k (pull q (fun _ => 3)) ≤ pull q (fun _ => 3) := by
  have bd := Executable.initial_pair _ (unit_bound j) (by norm_num)
  norm_num at bd
  constructor
  · intro s
    rw [P,conjugate]
    apply mul_le_mul_of_nonneg_left _ (pos _).le
    have lo : -3 ≤ R j (fun _ => -3) (project q s) := bd.1 _
    split
    · exact lo
    · unfold F
      split
      · split
        · exact le_min lo (le_max_of_le_left (by norm_num))
        · exact le_max_of_le_left lo
      · exact lo
  · intro s
    rw [P,conjugate]
    apply mul_le_mul_of_nonneg_left _ (pos _).le
    have hi : R j (fun _ => 3) (project q s) ≤ 3 := bd.2 _
    split
    · exact hi
    · unfold F
      split
      · split
        · exact min_le_of_left_le hi
        · exact max_le hi (min_le_of_left_le (by norm_num))
      · exact hi

theorem fixed_barriers {x : Node → ℝ} (hx : F j x = x) (k : ℕ) :
    V false j k ≤ pull false x ∧ pull true x ≤ V true j k := by
  constructor
  · apply (enclose _ _ _ _ (equation _ _).ge _).2
    intro s
    rw [conjugate]
    apply mul_le_mul_of_nonneg_left _ (pos _).le
    split
    · rename_i h
      change R j x _ ≤ x (project false s)
      have eq := congrFun hx (project false s)
      have p : (project false s).2.1 = false := h.1
      rw [← eq]
      unfold F
      split
      · simp only [p,Bool.false_eq_true,if_false]
        exact le_max_left _ _
      · exact le_rfl
    · exact (congrFun hx _).le
  · apply (enclose _ _ _ _ _ (equation _ _).le).1
    intro s
    rw [conjugate]
    apply mul_le_mul_of_nonneg_left _ (pos _).le
    split
    · rename_i h
      change x (project true s) ≤ R j x _
      have eq := congrFun hx (project true s)
      have p : (project true s).2.1 = true := h.1
      rw [← eq]
      unfold F
      split
      · exact min_le_left _ _
      · exact le_rfl
    · exact (congrFun hx _).ge

theorem local_eq (x y : ArenaNode k → ℝ) (s : ArenaNode k) {n : ℕ}
    (level : e s.2.2 < n)
    (tail : ∀ z, e z.2.2 ≤ n → x z = y z) : P q j k x s = P q j k y s := by
  rcases s with ⟨b,p,c⟩
  change e c < n at level
  have aux (d : Levels k) (hd : e d ≤ n) :
      roll (money q j k) x b p d = roll (money q j k) y b p d := by
    apply le_antisymm
    · exact Transport.local_mono _ _ _ _ _ _ fun a t => (tail (a,t,d) hd).le
    · exact Transport.local_mono _ _ _ _ _ _ fun a t => (tail (a,t,d) hd).ge
  have le : e (accept p c) ≤ n := by
    by_cases ok : e c < k+1
    · have he : e (accept p c) = e c + 1 :=
        congrArg Cube.Cube.exponent (accept_spec p c ok)
      omega
    · unfold accept
      unfold e at ok
      rw [dif_neg ok]
      exact level.le
  rw [P,formula,formula,aux c level.le]
  have he : (money q j k).accepted p c = accept p c := rfl
  rw [he,aux _ le]

theorem before_limit (x : Node → ℝ) (n : ℕ) (s : ArenaNode k) (small : e s.2.2 + n ≤ k) :
    (P q j k)^[n] (pull q x) s = pull q ((F j)^[n] x) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have level : e s.2.2 < k-n := by omega
    rw [local_eq q j _ (pull q ((F j)^[n] x)) s level (fun z hz => ih z (by omega))]
    rw [P,conjugate,if_neg (by intro h;omega)]
    rfl

#print axioms fixed_barriers
#print axioms before_limit
end DoubleSix.Personal

namespace DoubleSix.Personal
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited
open Function Filter Topology

variable (q j : Bool)

def seed (n : ℕ) (s : Node) : ArenaNode (n+1) :=
  (s.1,s.2.1,s.2.2.map (fun t => (⟨0,by omega⟩,t)))

theorem seed_level (n : ℕ) (s : Node) : e (seed n s).2.2 + n ≤ n+1 := by
  rcases s with ⟨b,t,_|p⟩
  · change 0+n ≤ n+1
    omega
  · change 1+n ≤ n+1
    omega

theorem seed_proj (n : ℕ) (s : Node) : project q (seed n s) = s := by
  have le := seed_level n s
  have h : e (seed n s).2.2 < n+1+1 := by omega
  unfold project owner
  rw [if_pos h]
  rcases s with ⟨b,t,_|p⟩ <;> rfl

noncomputable def normalized (n : ℕ) (s : Node) :=
  V q j (n+1) (seed n s) / stake (seed n s).2.2

theorem finite_bounds (n : ℕ) (s : Node) :
    (F j)^[n] (fun _ => -3) s ≤ normalized q j n s ∧
    normalized q j n s ≤ (F j)^[n] (fun _ => 3) s := by
  have init := initial q j (n+1)
  have a := enclose _ _ _ _ init.1 init.2
  have iter : (P q j (n+1))^[n] (V q j (n+1)) = V q j (n+1) :=
    IsFixedPt.iterate (equation _ _) n
  have M : Monotone ((P q j (n+1))^[n]) := (mono _ _).iterate n
  have lo := M a.1 (seed n s)
  have hi := M a.2 (seed n s)
  change _ ≤ (P q j (n+1))^[n] (V q j (n+1)) (seed n s) at lo
  change (P q j (n+1))^[n] (V q j (n+1)) (seed n s) ≤ _ at hi
  rw [iter,before_limit _ _ _ _ _ (seed_level n s),pull,seed_proj] at lo hi
  unfold normalized
  rw [le_div_iff₀ (pos _),div_le_iff₀ (pos _),mul_comm _ (stake _),mul_comm _ (stake _)]
  exact ⟨lo,hi⟩

theorem extremal_bound {x : Node → ℝ} (hx : F j x = x) (n : ℕ) (s : Node) :
    normalized false j n s ≤ x s ∧ x s ≤ normalized true j n s := by
  have h := fixed_barriers j hx (n+1)
  obtain ⟨lo,hi⟩ := And.intro (h.1 (seed n s)) (h.2 (seed n s))
  rw [pull,seed_proj] at lo hi
  unfold normalized
  rw [le_div_iff₀ (pos _),div_le_iff₀ (pos _),mul_comm _ (stake _)]
  exact ⟨lo,hi⟩

theorem limits :
    ∃ a b, Extrema.Envelope (F j) (fun _ => -3) (fun _ => 3) a b ∧
      Tendsto (normalized false j) atTop (𝓝 a) ∧ Tendsto (normalized true j) atTop (𝓝 b) := by
  obtain ⟨a,b,h⟩ := normalized_extrema j
  refine ⟨a,b,h,tendsto_pi_nhds.mpr fun s => ?_,tendsto_pi_nhds.mpr fun s => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pi_nhds.mp h.lower s)
      tendsto_const_nhds (fun n => (finite_bounds false j n s).1)
        (fun n => (extremal_bound j h.lowEq n s).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pi_nhds.mp h.upper s) (fun n => (extremal_bound j h.highEq n s).2)
        (fun n => (finite_bounds true j n s).2)

#print axioms limits
end DoubleSix.Personal

namespace DoubleSix.Personal
open DoubleSix.Unlimited Filter Topology Function Set

theorem union_values (j : Bool) :
    ∃ a b : Node → ℝ,
    IsLeast {x | F j x = x} a ∧ IsGreatest {x | F j x = x} b ∧
    IsLUB (range (normalized false j)) a ∧ IsGLB (range (normalized true j)) b ∧
    ∀ s n, (F j)^[n] (fun _ => -3) s ≤ normalized false j n s ∧
      normalized false j n s ≤ a s ∧ a s ≤ b s ∧ b s ≤ normalized true j n s ∧
      normalized true j n s ≤ (F j)^[n] (fun _ => 3) s := by
  obtain ⟨a,b,env,L,U⟩ := limits j
  have least : IsLeast {x | F j x = x} a := by
    refine ⟨env.lowEq,?_⟩
    intro x eq
    exact le_of_tendsto L (Eventually.of_forall fun n s => (extremal_bound j eq n s).1)
  have greatest : IsGreatest {x | F j x = x} b := by
    refine ⟨env.highEq,?_⟩
    intro x eq
    exact ge_of_tendsto U (Eventually.of_forall fun n s => (extremal_bound j eq n s).2)
  refine ⟨a,b,least,greatest,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩ s
    exact (extremal_bound j env.lowEq n s).1
  · intro z hz
    exact le_of_tendsto L (Eventually.of_forall fun n => hz ⟨n,rfl⟩)
  · rintro _ ⟨n,rfl⟩ s
    exact (extremal_bound j env.highEq n s).2
  · intro z hz
    exact ge_of_tendsto U (Eventually.of_forall fun n => hz ⟨n,rfl⟩)
  · intro s n
    exact ⟨(finite_bounds false j n s).1,(extremal_bound j env.lowEq n s).1,
      env.ordered.2.1 s,(extremal_bound j env.highEq n s).2,(finite_bounds true j n s).2⟩

#print axioms union_values
end DoubleSix.Personal
