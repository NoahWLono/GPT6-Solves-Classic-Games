import DoubleSix.Language
import Mathlib.Data.List.NodupEquivFin

/-! An executable interval code. Only the proofs construct the long list
of legal words. The functions use a table of small suffix cardinalities. -/
namespace DoubleSix.Static

def offset (w : Cell → ℕ) (a : Cell) : List Cell → ℕ
| [] => 0
| b::l => if b = a then 0 else w b + offset w a l

def select (w : Cell → ℕ) : List Cell → ℕ → Option (Cell × ℕ)
| [], _ => none
| b::l, i => if i < w b then some (b,i) else select w l (i-w b)

theorem locate (L : Cell → List Word) (w : Cell → ℕ) (ok : ∀ a, (L a).length = w a)
    (l : List Cell) {a : Cell} (h : a ∈ l) {i : ℕ} {t : Word}
    (hit : (L a)[i]? = some t) :
    (l.flatMap L)[offset w a l + i]? = some t ∧
    select w l (offset w a l + i) = some (a,i) := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.flatMap_cons,offset,select]
    by_cases e : b = a
    · subst b
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      simp only [if_true,Nat.zero_add,List.getElem?_append_left lt,hit]
      rw [← ok,if_pos lt]
      exact ⟨trivial,rfl⟩
    · rw [if_neg e, List.getElem?_append_right (by rw [ok]; omega),ok,
        if_neg (by omega),show w b + offset w a l + i - w b = offset w a l + i by omega]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

abbrev Table := ℕ → State → ℕ
def allLevels (n : ℕ) (w : Table) : Prop := ∀ p, p ≤ 24 → correct n p (w p)
def costs (w : Table) (p : ℕ) (s : State) (a : Cell) := w p (cut (p+1) s a)

def encode (n : ℕ) (w : Table) : ℕ → State → Word → ℕ
| 0,s,[a] => @List.idxOf Cell instBEqOfDecidableEq a (bars n s)
| p+1,s,a::l => offset (costs w p s) a (lines s) + encode n w p (cut (p+1) s a) l
| _,_,_ => 0

def decode (n : ℕ) (w : Table) : ℕ → State → ℕ → Option Word
| 0,s,i => (bars n s)[i]?.map (fun a => [a])
| p+1,s,i => (select (costs w p s) (lines s) i).bind fun z =>
    (decode n w p (cut (p+1) s z.1) z.2).map (z.1 :: ·)

variable {n : ℕ} {w : Table} (ok : allLevels n w)
include ok

theorem code_get {p : ℕ} (lim : p ≤ 24) {s : State} (x : s.x ≤ n) (y : s.y ≤ n)
    {l : Word} (h : l ∈ words n p s) :
    (words n p s)[encode n w p s l]? = some l ∧
     decode n w p s (encode n w p s l) = some l := by
  induction p generalizing s l with
  | zero =>
    rw [words] at h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    rw [words,encode,decode,List.getElem?_map,List.getElem?_idxOf m]
    exact ⟨rfl,rfl⟩
  | succ p ih =>
    rw [words] at h
    obtain ⟨a,m,q⟩ := List.mem_flatMap.mp h
    obtain ⟨l,c,rfl⟩ := List.mem_map.mp q
    have lp : p ≤ 24 := by omega
    obtain ⟨g,d⟩ := ih lp ((Nat.sub_le _ _).trans x) ((Nat.sub_le _ _).trans y) c
    let L (b : Cell) := (words n p (cut (p+1) s b)).map (b :: ·)
    have sz : ∀ b, (L b).length = costs w p s b := by
      intro b
      rw [List.length_map,length_words]
      exact ok p lp _ ((Nat.sub_le _ _).trans x) ((Nat.sub_le _ _).trans y)
    have tg : (L a)[encode n w p (cut (p+1) s a) l]? = some (a::l) := by
      unfold L
      rw [List.getElem?_map,g]
      rfl
    obtain ⟨one,two⟩ := locate L (costs w p s) sz (lines s) m tg
    refine ⟨one,?_⟩
    rw [encode,decode,two,Option.some_bind]
    rw [d]
    rfl

theorem code_range {l : Word} (h : l ∈ words n 24 (root n)) :
    encode n w 24 (root n) l < total n 24 (root n) := by
  rw [← length_words]
  exact (List.getElem?_eq_some_iff.mp (code_get ok le_rfl le_rfl le_rfl h).1).choose

theorem code_all {i : ℕ} (h : i < total n 24 (root n)) :
    ∃ l ∈ words n 24 (root n), encode n w 24 (root n) l = i ∧
      decode n w 24 (root n) i = some l := by
  rw [← length_words] at h
  let l := (words n 24 (root n))[i]
  have m : l ∈ words n 24 (root n) := List.getElem_mem h
  obtain ⟨g,d⟩ := code_get ok le_rfl le_rfl le_rfl m
  obtain ⟨lt,t⟩ := List.getElem?_eq_some_iff.mp g
  have e : encode n w 24 (root n) l = i := by
    have j := List.idxOf_getElem (distinct n 24 (root n)) _ lt
    rw [t] at j
    exact j.symm.trans (List.idxOf_getElem (distinct n 24 (root n)) i h)
  exact ⟨l,m,e,e ▸ d⟩

#print axioms code_get
#print axioms code_all
end DoubleSix.Static
