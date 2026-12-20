import DoubleSix.CashOptimal

/-! Ordinary turns without offers consist of a uniform lottery and a
finite choice tree. Each choice is an entire mandatory checker play. -/
namespace DoubleSix.Cash
open DoubleSix.Arena
noncomputable section
variable {S X Y : Type}

/-- A tree with no stake change. -/
def plain : Tree S → Prop
| .pay a => 1 ≤ |a| ∧ |a| ≤ 3
| .next _ => True
| .toss _ l r | .fork _ l r => plain l ∧ plain r
| .raise _ => False

theorem plain_ok (t : Tree S) (h : plain t) :
    valid t ∧ (∀ i, quiet i t) ∧ ∀ B : ℝ, 3 ≤ B → cash (fun _ => B) t ≤ B := by
  induction t with
  | pay a => exact ⟨h,fun _ => trivial,fun _ b => h.2.trans b⟩
  | next s => exact ⟨trivial,fun _ => trivial,fun _ _ => le_rfl⟩
  | fork p l r a b =>
    obtain ⟨v,q,c⟩ := a h.1
    obtain ⟨u,w,d⟩ := b h.2
    exact ⟨⟨v,u⟩,fun j => ⟨q j,fun _ => w j⟩,fun B m => max_le (c B m) (d B m)⟩
  | toss p l r a b =>
    obtain ⟨v,q,c⟩ := a h.1
    obtain ⟨u,w,d⟩ := b h.2
    exact ⟨⟨v,u⟩,fun j => ⟨q j,w j⟩,fun B m => p.upper (c B m) (d B m)⟩
  | raise t _ => exact h.elim

def draw (n : ℕ) : Prob :=
  ⟨1/((n:ℝ)+1),by positivity, (div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul];exact le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

def lottery (f : X → Tree S) : List X → Tree S
| [] => .pay 1
| [r] => f r
| r::s::rs => .toss (draw (rs.length+1)) (f r) (lottery f (s::rs))

theorem draw_mean (n : ℕ) (p : 0 < n) (a b : ℝ) :
    (draw n).mix a (b / n) = (a+b)/((n:ℝ)+1) := by
  have u : (0:ℝ) < n := by exact_mod_cast p
  unfold draw Prob.mix
  dsimp only
  field_simp
  ring

theorem mean (f : X → Tree S) (ev : Tree S → ℝ)
    (avg : ∀ p l r, ev (.toss p l r) = p.mix (ev l) (ev r)) (rs : List X)
    (live : rs ≠ []) :
    ev (lottery f rs) = (rs.map fun r => ev (f r)).sum / rs.length := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => simp [lottery]
    | cons s rs =>
      rw [lottery,avg,ih (List.cons_ne_nil _ _),List.length_cons,draw_mean (rs.length+1) (by omega)]
      simp

theorem plain_lottery (f : X → Tree S) (h : ∀ r, plain (f r)) (rs : List X) :
    plain (lottery f rs) := by
  induction rs with
  | nil => simp [lottery,plain]
  | cons r rs ih =>
    cases rs with
    | nil => exact h r
    | cons s rs => exact ⟨h r,ih⟩

def branches (f : X → Tree S) : Choice X → Tree S
| .leaf x => f x
| .high l r => .fork false (branches f l) (branches f r)
| .low l r => .fork true (branches f l) (branches f r)

theorem branches_bell (f : X → Tree S) (x : S → ℝ) (t : Choice X) :
    bell false x (branches f t) = fold (fun a => bell false x (f a)) t := by
  induction t with
  | leaf _ => rfl
  | low _ _ a b | high _ _ a b => simp [branches,fold,bell,a,b]

theorem branches_risk (f : X → Tree S) (x : S → ℝ) (t : Choice X) :
    ∃ a, risk x (branches f t) = risk x (f a) := by
  induction t with
  | leaf a => exact ⟨a,rfl⟩
  | low l r a b | high l r a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    change ∃ a, max (risk x (branches f l)) (risk x (branches f r)) = risk x (f a)
    rw [hu,hv]
    rcases le_total (risk x (f u)) (risk x (f v)) with h|h
    · exact ⟨v,max_eq_right h⟩
    exact ⟨u,max_eq_left h⟩

theorem plain_tree (f : X → Tree S) (g : Y → X) (p : Bool) (b : Y) (l : List Y)
    (ok : ∀ y, plain (f (g y))) :
    plain (branches f (Full.tree p (g b) (l.map g))) := by
  induction l with
  | nil => exact ok b
  | cons y ys ih => cases p <;> exact ⟨ok y,ih⟩

end
end DoubleSix.Cash
