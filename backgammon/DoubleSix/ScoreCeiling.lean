import DoubleSix.Contest

/-! A Pascal upper bound for the standard fifteen-checker opening.
The minimizing player may relinquish the extra offer opportunities.
This proof uses the actual checker moves through the Duplex theorem. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m : ℕ}

theorem award_points (l : Side) (d : Capped k) :
    Cube.stake (decode d) * Cube.factor l false (decode d) =
      Cube.stake (decode d) * Cube.factor l false Cube.center := by
  rw [Cube.ordinary,Cube.ordinary]

theorem sale {hk : 0 < k} {c d} (rel : Link hk c d) (l : Side) :
    Cube.stake (decode d) * Cube.factor l false (decode d) = points c l := by
  rw [award_points]
  rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem allowed {hk : 0 < k} {c d} (rel : Link hk c d)
    (h : (stage k n m).canOffer false d = true) : c=none ∧ d=none := by
  rcases rel with x|⟨_,rfl⟩
  · exact x
  simp [stage,matchLayer,layer,eligible,Post.paid,decode] at h

theorem rise (hk : 0 < k) (n m : ℕ) :
    (stage k n m).accepted false none = Post.paid hk := Post.take hk

theorem upper_price (hk : 0 < k) (hn : 1 < n) (hm : 1 < m) (r : Reward)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (win : ∀ j : ℕ, 0 < j → j ≤ 6 → F k (n-j) m ≤ a * r j + b)
    (loss : ∀ j : ℕ, 1 ≤ j → j < m → F k n (m-j) ≤ b) :
    F k n m ≤ a * H r + b := by
  let v : Coordinate.Units := ⟨a,b,ha⟩
  have good (j : ℕ) (hj : 0 < j) (le : j ≤ 6) :
      probability.eval (prizes k n m false j) ≤ v.eval (r j) := by
    rw [gains _ hn hm hj]
    exact win j hj le
  have bad (j : ℕ) (hj : 0 < j) :
      probability.eval (prizes k n m true j) ≤ v.eval 0 := by
    rw [loses _ hn hm hj]
    change _ ≤ a * 0 + b
    rw [mul_zero,zero_add]
    by_cases h : j < m
    · exact loss j hj h
    rw [F,if_neg (by omega),if_pos (by omega)]
    exact hb
  let R := fun (u : Coordinate.Units) d c => u=probability ∧ Link hk c d
  let q := terms r
  have cmp : Duplex (stage k n m) q R v := by
    constructor
    · intro u
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro d c ⟨rfl,rel⟩ p l
        change probability.eval (prizes _ _ _ p
          (Cube.stake (decode d) * Cube.factor l false (decode d))) ≤ v.eval (q.win p c l)
        rw [sale rel]
        cases p
        · exact good _ (pts c l).1 (pts c l).2
        · exact bad _ (pts c l).1
      · rintro d c ⟨rfl,rel⟩ yes
        obtain ⟨rfl,rfl⟩ := allowed (n:=n) (m:=m) rel yes
        exact Or.inr ⟨rfl,good 1 Nat.one_pos (by decide),rfl,Or.inr ⟨rfl,rise hk n m⟩⟩
    · intro u d c _ opt
      exact False.elim (Bool.false_ne_true opt)
  have init : probability.eval (-1) ≤ v.eval 0 := by
    rw [chance]
    change _ ≤ a * 0 + b
    simpa using hb
  have hi := cmp.opening (u:=probability) (i:=-1) (j:=0)
    (by rintro u c d ⟨rfl,_⟩; exact init) ⟨rfl,center⟩
  rw [price k (by omega : 0 < n) (by omega : 0 < m)] at hi
  exact hi

theorem ceiling_step (hk : 0 < k) (hn : 1 < n) (hm : 1 < m)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (win : ∀ j : ℕ, 0 < j → F k (n-j) m ≤ a * P k (n-j))
    (loss : ∀ j : ℕ, 1 ≤ j → j < m → F k n (m-j) ≤ b * P k n) :
    F k n m ≤ (a+b)*P k n := by
  have bonus := mul_nonneg hb ((sequence hk).positive n).le
  have h := upper_price hk hn hm (window (P k) n) a (b * P k n) ha bonus
    (fun j hj _ => (win j hj).trans (le_add_of_nonneg_right bonus)) loss
  rw [← (sequence hk).step (by omega : 0 < n),← add_mul] at h
  exact h

theorem majorant (hk : 0 < k) : Strips.Majorant (P k) (F k) 1 := by
  refine ⟨fun i => ((sequence hk).positive i).le,Nat.one_pos,?_,?_,?_,?_⟩
  · intro n m hm small
    obtain rfl : m=1 := by omega
    by_cases e : n=0
    · simp [e,P,F]
    exact crawford_le hk (by omega)
  · intro m _
    simp [P,F]
  · intro m hm
    rw [Boundary.first]
    linarith [(edge hk (show 0 < m by omega)).2]
  intro n m hn hm
  exact ceiling_step hk hn hm

theorem binomial (hk : 0 < k) (n : ℕ) (hm : 0 < m) :
    F k n m ≤ ((n+(m-1)).choose (m-1) : ℝ) * P k n := by
  simpa only [Strips.upper,Strips.level,Nat.div_one] using (majorant hk).choose n m hm

#print axioms ceiling_step
#print axioms binomial
end DoubleSix.Contest
