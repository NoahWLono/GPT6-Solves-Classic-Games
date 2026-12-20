import DoubleSix.Search

/-! Exact executable search for the two normalized extremal values of
standard backgammon. The two results may differ. No integrability claim
is made here about a strategy pair realizing either table. -/
namespace DoubleSix.Extremal
open DoubleSix.Unlimited DoubleSix.Executable DoubleSix.Arena
open Filter Topology Set Function

variable (j : Bool)

theorem wider : (fun _ => -4) ≤ F j (fun _ => -4) ∧ F j (fun _ => 4) ≤ (fun _ => 4) := by
  have wide : Bounded (unitRoll j) (-4) 4 := by
    have h := unit_bound j
    constructor
    · intro t c
      constructor <;> linarith [(h.1 t c).1,(h.1 t c).2]
    · intro t c l
      constructor <;> linarith [(h.2 t c l).1,(h.2 t c l).2]
  have bd := initial_pair _ wide (by norm_num)
  norm_num at bd
  constructor
  · intro s
    have h : -4 ≤ R j (fun _ => -4) s := bd.1 s
    unfold F
    split
    · split
      · exact le_min h (le_max_of_le_left (by norm_num))
      · exact le_max_of_le_left h
    · exact h
  · intro s
    have h : R j (fun _ => 4) s ≤ 4 := bd.2 s
    unfold F
    split
    · split
      · exact min_le_of_left_le h
      · exact max_le h (min_le_of_left_le (by norm_num))
    · exact h

def system (upper : Bool) (s : Node) :=
  if upper then Piecewise.dual (Circuit.program j s) else Circuit.program j s

theorem sys_low : Search.op (system j false) = F j :=
  funext fun x => funext fun s => Circuit.program_eq j s x

noncomputable def reflected (x : Node → ℝ) := -F j (-x)

theorem sys_high : Search.op (system j true) = reflected j := by
  funext x s
  simp [Search.op,system,Piecewise.dual_eq,Circuit.program_eq,reflected]

theorem reflect_iter (n : ℕ) : (reflected j)^[n] (fun _ => -3) =
    -((F j)^[n] (fun _ => 3)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,reflected,neg_neg]

private theorem neg_le {x y : Node → ℝ} (h : x ≤ y) : -y ≤ -x :=
  fun s => neg_le_neg (h s)

theorem models :
    ∃ a b, Search.Model (system j false) a ∧ Search.Model (system j true) (-b) ∧
      IsLeast {x | F j x = x} a ∧ IsGreatest {x | F j x = x} b ∧
      IsLUB (range (Personal.normalized false j)) a ∧
      IsGLB (range (Personal.normalized true j)) b := by
  obtain ⟨a,b,least,great,rat,low,high⟩ := Germ.rational_extrema j
  obtain ⟨u,v,env,L,U⟩ := Personal.limits j
  have ea : u = a := le_antisymm
    (le_of_tendsto L (Eventually.of_forall fun n => low.1 ⟨n,rfl⟩)) (least.2 env.lowEq)
  subst u
  have eb : v = b := le_antisymm (great.2 env.highEq)
    (ge_of_tendsto U (Eventually.of_forall fun n => high.1 ⟨n,rfl⟩))
  subst v
  refine ⟨a,b,?_,?_,least,great,low,high⟩
  · constructor
    · rw [sys_low]; exact monotone j
    · rw [sys_low]; exact (wider j).1
    · exact env.ordered.1
    · rw [sys_low]; exact least
    · exact fun s => (rat s).1
    · rw [sys_low]; exact env.lower
  · constructor
    · rw [sys_high]
      intro x y h
      exact neg_le (monotone j (neg_le h))
    · rw [sys_high,reflected,show -(fun _ : Node => (-4:ℝ)) = (fun _ => 4) from
        funext fun _ => neg_neg _]
      exact neg_le (wider j).2
    · exact neg_le env.ordered.2.2
    · rw [sys_high]
      constructor
      · change -F j (- -b) = -b
        rw [neg_neg,env.highEq]
      · intro x h
        have fixed : F j (-x) = -x := by
          change -F j (-x) = x at h
          simpa using congrArg Neg.neg h
        exact (neg_le (great.2 fixed)).trans_eq (neg_neg x)
    · intro s
      obtain ⟨q,hq⟩ := (rat s).2
      exact ⟨-q,by simp [hq]⟩
    · rw [sys_high]
      exact env.upper.neg.congr fun n => (reflect_iter j n).symm


open DoubleSix.Enumerate (Fifteen)
variable (size : Fifteen)

def domain (size : Fifteen) : List Node :=
  (Enumerate.positions size).flatMap fun b =>
    [(b,false,none),(b,true,none),(b,false,some false),(b,true,some false),
     (b,false,some true),(b,true,some true)]

theorem covers (s : Node) : s ∈ domain size := by
  refine List.mem_flatMap.mpr ⟨s.1,Enumerate.position_mem _ s.1,?_⟩
  rcases s with ⟨b,t,_|c⟩
  · cases t <;> simp
  · cases t <;> cases c <;> simp

theorem exists_code (upper : Bool) : ∃ n, Search.verify (system j upper)
    (domain size) (Search.decode (domain size) n) = true := by
  obtain ⟨_,_,l,u,_⟩ := models j
  cases upper
  · exact Search.succeeds _ _ (covers size) l
  · exact Search.succeeds _ _ (covers size) u

def certificate (upper : Bool) : Search.Proof Node :=
  Search.decode (domain size) (Nat.find (exists_code j size upper))

theorem passes (upper : Bool) : Search.verify (system j upper) (domain size)
    (certificate j size upper) = true := Nat.find_spec (exists_code j size upper)

def lower := (certificate j size false).x
def upper (s : Node) := -(certificate j size true).x s

theorem solves :
    IsLeast {x | F j x = x} (embed (lower j size)) ∧
    IsGreatest {x | F j x = x} (embed (upper j size)) ∧
    IsLUB (range (Personal.normalized false j)) (embed (lower j size)) ∧
    IsGLB (range (Personal.normalized true j)) (embed (upper j size)) := by
  obtain ⟨a,b,l,u,res⟩ := models j
  have L : embed (lower j size) = a := Search.sound _ _ (covers size) l _ (passes j size false)
  have U : embed (upper j size) = b := by
    have e := Search.sound _ _ (covers size) u _ (passes j size true)
    funext s
    have v := congrFun e s
    simp [embed,upper,Piecewise.cast] at v ⊢
    rw [v,neg_neg]
  rw [L,U]
  exact res

def uniqueTest : Bool := (domain size).all fun s => decide (lower j size s = upper j size s)

theorem decides :
    uniqueTest j size = true ↔ ∃! x, F j x = x := by
  obtain ⟨l,h,_⟩ := solves j size
  simp only [uniqueTest,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro eq
    have equal : embed (lower j size) = embed (upper j size) :=
      congrArg embed (funext fun s => eq s (covers size s))
    refine ⟨_,l.1,fun x fixed => le_antisymm ?_ (l.2 fixed)⟩
    rw [equal]
    exact h.2 fixed
  · intro uniq s _
    have eq := uniq.unique l.1 h.1
    exact Rat.cast_injective (congrFun eq s :
      (lower j size s : ℝ) = (upper j size s : ℝ))

#print axioms models
#print axioms solves
#print axioms decides
end DoubleSix.Extremal
