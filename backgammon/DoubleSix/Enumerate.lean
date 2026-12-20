import DoubleSix.Initial
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List

/-! A deliberately exhaustive, executable baseline. It does not require a
computable Fintype instance for the subtype of legal positions. -/
namespace DoubleSix.Enumerate
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Executable

instance (b : Board) : Decidable (Valid 15 b) := by unfold Valid; infer_instance

theorem entry_finite (b : Board) :
    (∃ d ∈ List.range 7, Allows b d 25) ↔ ∃ d, Allows b d 25 :=
  ⟨fun ⟨d,_,h⟩ => ⟨d,h⟩,
   fun ⟨d,h⟩ => ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

instance (b : Board) : Decidable (unlocked b) := by
  unfold unlocked
  rw [← entry_finite,← entry_finite]
  infer_instance

def sides : Nat → List Side
| 0 => [[]]
| n+1 => (List.range 26).flatMap fun p => (sides n).map (p :: ·)

theorem side_mem {n : Nat} {s : Side} (len : s.length=n) (limit : ∀ i ∈ s, i ≤ 25) :
    s ∈ sides n := by
  subst n
  induction s with
  | nil => exact List.mem_cons_self
  | cons p s ih =>
    rw [List.length_cons,sides]
    exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr
      (Nat.lt_succ_of_le (limit p List.mem_cons_self)),
      List.mem_map.mpr ⟨s,ih (fun i hi => limit i (List.mem_cons_of_mem _ hi)),rfl⟩⟩

def select (b : Board) : List Position :=
  if h : Valid 15 b ∧ unlocked b ∧ ¬finished b then [⟨b,h⟩] else []

/-- Pass the size at run time. This keeps the exponential list out of
the initializer of any executable that imports the module. -/
abbrev Fifteen := {n : ℕ // n = 15}

def positions (size : Fifteen) : List Position :=
  (sides size.val).flatMap fun a => (sides size.val).flatMap fun b => select (a,b)

theorem position_mem (size : Fifteen) (s : Position) : s ∈ positions size := by
  rcases size with ⟨n,h⟩
  subst n
  have v := s.property.1
  refine List.mem_flatMap.mpr ⟨s.val.1,side_mem v.1 v.2.2.1,
    List.mem_flatMap.mpr ⟨s.val.2,side_mem v.2.1 v.2.2.2.1,?_⟩⟩
  change s ∈ select s.val
  rw [select,dif_pos s.property]
  exact List.mem_cons_self

def contexts (k : Nat) : List (Capped k) :=
  none :: (List.finRange k).flatMap fun i => [some (i,false),some (i,true)]

theorem contexts_all (k : Nat) (c : Capped k) : c ∈ contexts k := by
  rcases c with _|⟨i,t⟩
  · exact List.mem_cons_self
  · simp [contexts]
    cases t <;> simp

def domain (size : Fifteen) (k : ℕ) : List (State (Capped k)) :=
  (positions size).flatMap fun b => (contexts k).flatMap fun c =>
    [(b,false,c),(b,true,c)]

theorem covers (size : Fifteen) (k : ℕ) (s : State (Capped k)) : s ∈ domain size k := by
  refine List.mem_flatMap.mpr ⟨s.1,position_mem size s.1,
    List.mem_flatMap.mpr ⟨s.2.2,contexts_all _ _,?_⟩⟩
  rcases s with ⟨b,t,c⟩
  cases t <;> simp

variable {X : Type} [DecidableEq X]

def read : List X → List ℚ → X → ℚ
| a::as, q::qs, x => if x=a then q else read as qs x
| _, _, _ => 0

theorem read_tabulation (f : X → ℚ) (keys : List X) (x : X) (m : x ∈ keys) :
    read keys (keys.map f) x = f x := by
  induction keys with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,read]
    split
    · congr; symm; assumption
    · exact ih ((List.mem_cons.mp m).resolve_left (by assumption))

def fromCode (keys : List X) (n : ℕ) :=
  read keys (((Encodable.decode n : Option (List ℚ))).getD [])

theorem encode_all (keys : List X) (coverage : ∀ x, x ∈ keys) (f : X → ℚ) :
    ∃ n, fromCode keys n = f := by
  refine ⟨Encodable.encode (keys.map f),?_⟩
  unfold fromCode
  rw [Encodable.encodek]
  exact funext fun x => read_tabulation f keys x (coverage x)

variable {k : ℕ} (r : Rewards (Capped k)) (size : Fifteen)

def verify (size : Fifteen) (f : Vector (Capped k)) : Bool :=
  (domain size k).all fun s => decide (step r f s = f s)

theorem verify_iff (f : Vector (Capped k)) :
    verify r size f = true ↔ step r f = f := by
  simp only [verify,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => funext fun s => h s (covers size k s),fun h s _ => congrFun h s⟩

theorem sound (f : Vector (Capped k)) (h : verify r size f = true) :
    embed f = value _ (game (terms r)) := by
  have fixed := (verify_iff r size f).mp h
  exact (unique _ _).unique ((exact_step r f).symm.trans (congrArg embed fixed)) (equation _ _)

theorem complete (v : Vector (Capped k)) (h : embed v = value _ (game (terms r))) :
    ∃ n : ℕ, verify r size (fromCode (domain size k) n) = true := by
  obtain ⟨n,eq⟩ := encode_all _ (covers size k) v
  refine ⟨n,?_⟩
  rw [eq,verify_iff]
  have real : embed (step r v) = embed v := by rw [exact_step,h,equation]
  exact funext fun s => Rat.cast_injective (congrFun real s : (step r v s : ℝ) = (v s : ℝ))

#print axioms sound
#print axioms complete
end DoubleSix.Enumerate
