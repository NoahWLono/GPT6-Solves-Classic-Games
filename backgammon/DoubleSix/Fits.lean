import DoubleSix.Language

/-! The static language in terms of occupancies. Bar counts are at
index zero of the word's coordinate function, ordinary points follow. -/
namespace DoubleSix.Static
abbrev Profile := ℕ → Cell

def put (v : Profile) : ℕ → Word
| 0 => [v 0]
| p+1 => v (p+1) :: put v p

def read : ℕ → Word → Profile
| 0,a::_ => fun _ => a
| p+1,a::l => fun i => if i=p+1 then a else read p l i
| _,[] => fun _ => (0,0)

theorem put_ext {v w : Profile} {p : ℕ} (h : ∀ i ≤ p, v i = w i) : put v p = put w p := by
  induction p with
  | zero => rw [put,put,h _ le_rfl]
  | succ p ih =>
    rw [put,put,h _ le_rfl,ih (fun i l => h i (by omega))]

theorem put_read {p n : ℕ} {s : State} {l : Word} (m : l ∈ words n p s) :
    put (read p l) p = l := by
  induction p generalizing l s with
  | zero =>
    rw [words] at m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    rfl
  | succ p ih =>
    rw [words] at m
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨l,c,rfl⟩ := List.mem_map.mp h
    simp only [put,read,if_true]
    rw [put_ext (w := read p l) (by
      intro i u
      exact if_neg (by omega)),ih c]

def mass (f : ℕ → ℕ) : ℕ → ℕ
| 0 => f 0
| p+1 => f (p+1) + mass f p

def first (v : Profile) (p : ℕ) := (v p).1
def second (v : Profile) (p : ℕ) := (v p).2
def each (p : ℕ) (F : ℕ → Prop) := ∀ i, 0 < i → i ≤ p → F i
def clear (v : Profile) (p : ℕ) := (v p).1 = 0 ∨ (v p).2 = 0
def shut (v : Profile) (p : ℕ) :=
  (p ≤ 6 → 2 ≤ (v p).1) ∧ (19 ≤ p → 2 ≤ (v p).2)

def missing (v : Profile) (p : ℕ) := p ≤ 6 → (v p).1 < 2 ∧ (v p).2 = 0

def fits (n p : ℕ) (s : State) (v : Profile) :=
  mass (first v) p ≤ s.x ∧ mass (second v) p ≤ s.y ∧
  (s.x < n ∨ 0 < mass (first v) p) ∧ (s.y < n ∨ 0 < mass (second v) p) ∧
  each p (clear v) ∧ ¬(s.closed ∧ each p (shut v) ∧ 0 < (v 0).1 ∧ 0 < (v 0).2) ∧
  ¬(s.waiting ∧ each p (missing v) ∧ 0 < (v 0).2)

theorem each_next (p : ℕ) (F : ℕ → Prop) :
    each (p+1) F ↔ F (p+1) ∧ each p F := by
  constructor
  · exact fun h => ⟨h _ (by omega) le_rfl,fun i l r => h i l (by omega)⟩
  · rintro ⟨a,b⟩ i l r
    by_cases e : i = p+1
    · exact e.symm ▸ a
    · exact b _ l (by omega)

theorem fits_next {p n : ℕ} {s : State} {v : Profile} (x : s.x ≤ n) (y : s.y ≤ n) :
    fits n (p+1) s v ↔ v (p+1) ∈ lines s ∧ fits n p (cut (p+1) s (v (p+1))) v := by
  simp only [fits,mem_lines,mass,cut,Bool.and_eq_true,decide_eq_true_eq,each_next,
    first,second,clear,shut,missing]
  constructor
  · rintro ⟨a,b,c,d,⟨e,f⟩,g,h⟩
    refine ⟨⟨by omega,by omega,e⟩,by omega,by omega,by omega,by omega,f,?_,?_⟩
    exact fun ⟨⟨z,t⟩,u,j⟩ => g ⟨z,⟨t,u⟩,j⟩
    exact fun ⟨⟨z,t⟩,u,j⟩ => h ⟨z,⟨t,u⟩,j⟩
  · rintro ⟨⟨a,b,c⟩,d,e,f,g,h,k,l⟩
    refine ⟨by omega,by omega,by omega,by omega,⟨c,h⟩,?_,?_⟩
    exact fun ⟨z,⟨t,u⟩,j⟩ => k ⟨⟨z,t⟩,u,j⟩
    exact fun ⟨z,⟨t,u⟩,j⟩ => l ⟨⟨z,t⟩,u,j⟩

theorem put_iff {n p : ℕ} {s : State} {v : Profile} (x : s.x ≤ n) (y : s.y ≤ n) :
    put v p ∈ words n p s ↔ fits n p s v := by
  induction p generalizing s with
  | zero =>
    have tr : ∀ F, each 0 F := fun _ _ _ _ => by omega
    simp only [put,words,List.mem_map,List.cons.injEq,and_true,exists_eq_right,mem_bars,
      fits,first,second,mass,tr,true_and]
  | succ p ih =>
    rw [put,mem_next,fits_next x y,ih ((Nat.sub_le _ _).trans x) ((Nat.sub_le _ _).trans y)]

#print axioms put_iff
end DoubleSix.Static
