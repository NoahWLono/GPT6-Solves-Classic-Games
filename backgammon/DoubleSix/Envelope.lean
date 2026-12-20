import DoubleSix.Mixture
import DoubleSix.CrawfordRange
import DoubleSix.ScorePair

/-! Finite score certificates. All local checks use natural numbers.
The same certificate covers every positive cap. -/
namespace DoubleSix.Envelope
open DoubleSix.Contest

structure Claim where
  v : ℕ
  x : ℕ := 0
  y : ℕ := 0
  a : ℕ := 0
  b : ℕ := 0
deriving Inhabited

abbrev Book := ℕ → ℕ → Claim

def opposite (t : Book) (n m v len : ℕ) : Bool :=
  (List.range len).all fun a => [1,2,3].all fun f =>
    let j := 2^a * f
    decide (2*v ≤ (t (n-j) m).v + (t n (m-j)).v)

def legal (s : ℕ) (t : Book) (n m : ℕ) : Prop :=
  let c := t n m
  let d := (t n (m-1)).v
  c.v = 0 ∨
  (n=0 ∧ c.v ≤ s) ∨
  (0<n ∧ n≤m ∧ 2*c.v ≤ s) ∨
  (0<n ∧ m=1 ∧ c.v * 2^n ≤ s) ∨
  (n=1 ∧ 0<m ∧ c.v * 2^(crawl m) + s ≤ s * 2^(crawl m)) ∨
  (0<n ∧ 0<m ∧ c.v ≤ d) ∨
  (1<m ∧ m≤n ∧ 2*c.v ≤ s ∧ n ≤ 2^c.a ∧ opposite t n m c.v c.a) ∨
  (1<n ∧ 1<m ∧ 2*c.v ≤ c.x+c.y ∧ c.y ≤ c.x ∧
    0<c.b ∧ c.a ≤ c.b ∧ (0<c.a ∨ c.x=c.y) ∧
    c.x ≤ (t (n-1) m).v ∧ c.y ≤ (t n (m-3)).v ∧
    c.b*c.x ≤ (c.b-c.a)*d+c.a*(t (n-2) m).v ∧
    c.b*c.y ≤ (c.b-c.a)*d+c.a*(t n (m-6)).v)

instance (s : ℕ) (t : Book) (n m : ℕ) : Decidable (legal s t n m) := by
  unfold legal
  infer_instance

variable {s n m k i j : ℕ} {t : Book}

def Pays (k s : ℕ) (t : Book) (n m : ℕ) :=
  ((t n m).v : ℝ) ≤ s * F k n m

theorem blend {b a x d v : ℕ} {z w : ℝ} (ab : a ≤ b)
    (h : b*x ≤ (b-a)*d+a*v) (hd : (d:ℝ) ≤ z) (hv : (v:ℝ) ≤ w) :
    (b:ℝ)*x ≤ (b-a)*z+a*w := by
  have g : (b:ℝ)*x ≤ (↑(b-a:ℕ) : ℝ)*d+a*v := by exact_mod_cast h
  rw [Nat.cast_sub ab] at g
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left hd
    (sub_nonneg.mpr (by exact_mod_cast ab))) (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)))

theorem reflected {len : ℕ} (hs : 0 < s) (hm : 1 < m) (le : m ≤ n)
    (cap : 2*(t n m).v ≤ s) (size : n ≤ 2^len) (opp : opposite t n m (t n m).v len)
    (before : ∀ i j, i ≤ n → j ≤ m → i+j < n+m → Pays k s t i j) :
    Pays k s t n m := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast hs
  unfold Pays
  rw [← div_le_iff₀' pos]
  suffices h : 2 * (((t n m).v:ℝ) / s) ≤ 2 * F k n m by linarith only [h]
  apply mirror hm le
  intro j hj eq
  rw [← mul_div_assoc,div_le_iff₀ pos,mul_comm _ (s:ℝ),mul_add]
  rcases eq with ⟨a,f,lo,hi,rfl⟩
  by_cases b : a < len
  · refine le_trans ?_ (add_le_add (before (n-2^a*f) m (by omega) le_rfl (by omega))
      (before n (m-2^a*f) le_rfl (by omega) (by omega)))
    simp only [opposite,List.all_eq_true,List.mem_range,decide_eq_true_eq] at opp
    exact_mod_cast opp a b f (by simp; omega)
  have jump : n ≤ 2^a*f := size.trans ((Nat.pow_le_pow_right (by decide) (by omega :
    len ≤ a)).trans (Nat.le_mul_of_pos_right _ lo))
  rw [Nat.sub_eq_zero_of_le jump,Nat.sub_eq_zero_of_le (le.trans jump),
    show F k 0 m=1 by simp [F],show F k n 0=0 by simp [F,show n ≠ 0 by omega]]
  simpa only [mul_one,mul_zero,add_zero] using
    (show (2:ℝ)*(t n m).v ≤ s by exact_mod_cast cap)

theorem step (hk : 0 < k) (hs : 0 < s) (h : legal s t n m)
    (before : ∀ i j, i ≤ n → j ≤ m → i+j < n+m → Pays k s t i j) :
    Pays k s t n m := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast hs
  unfold Pays
  rcases h with e | ⟨rfl,a⟩ | ⟨hn,nm,a⟩ | ⟨hn,rfl,a⟩ | ⟨rfl,hm,a⟩ |
    ⟨hn,hm,a⟩ | ⟨hm,le,cap,size,opp⟩ | ⟨hn,hm,amt,xy,hb,ab,live,x,y,u,v⟩
  · rw [e,Nat.cast_zero]
    exact mul_nonneg pos.le (baseline hk _ _).1
  · rw [show F k 0 m=1 by simp [F],mul_one]
    exact_mod_cast a
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ahead hk hn nm) pos.le)
    have u : 2*((t n m).v:ℝ) ≤ s := by exact_mod_cast a
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (crawford_halves hk hn) pos.le)
    rw [one_div_pow,mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast a
  · have hi := (crawford_both hk hm).2
    have e := flip k Nat.one_pos hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show 1-(1/2:ℝ)^(crawl m) ≤ F k 1 m by linarith only [hi,e]) pos.le)
    rw [one_div_pow,mul_sub,mul_one,mul_one_div,le_sub_iff_add_le,
      ← le_sub_iff_add_le',div_le_iff₀ (by positivity),sub_mul]
    have r : ((t 1 m).v:ℝ)*2^(crawl m) + s ≤ (s:ℝ)*2^(crawl m) := by exact_mod_cast a
    linarith only [r]
  · exact (Nat.cast_le.mpr a).trans ((before n (m-1) le_rfl (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (higher hk hn (Nat.sub_le _ 1)) pos.le))
  · exact reflected hs hm le cap size opp before
  let c := t n m
  have hwin (i j : ℕ) (hi : 0 < i) (le : i ≤ j) :
      ((t (n-i) m).v:ℝ) ≤ s*F k (n-j) m :=
    (before (n-i) m (by omega) le_rfl (by omega)).trans
      (mul_le_mul_of_nonneg_left (lower hk (by omega) (by omega)) pos.le)
  have hloss (i j : ℕ) (hi : 0 < i) (le : j ≤ i) :
      ((t n (m-i)).v:ℝ) ≤ s*F k n (m-j) :=
    (before n (m-i) le_rfl (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (higher hk (by omega) (by omega)) pos.le)
  have z : 2*(c.v:ℝ) ≤ c.x+c.y := by exact_mod_cast amt
  refine le_trans (show (c.v:ℝ) ≤ (c.x+(c.y:ℝ))/2 by linarith only [z]) ?_
  refine mixture_step (a:=c.a) (b:=c.b) hk hn hm pos (by exact_mod_cast xy)
    (Nat.cast_nonneg _) (by exact_mod_cast hb) (by exact_mod_cast ab) (by exact_mod_cast live) ?_ ?_
  · intro f lo hi
    exact ⟨(Nat.cast_le.mpr x).trans (hwin 1 f (by decide) lo),
      (Nat.cast_le.mpr y).trans (hloss 3 f (by decide) hi)⟩
  intro f lo hi
  have d := hloss 1 1 (by decide) le_rfl
  exact ⟨blend ab u d (hwin 2 _ (by decide) (by omega)),
         blend ab v d (hloss 6 _ (by decide) (by omega))⟩

def checked (s : ℕ) (t : Book) (N M : ℕ) : Bool :=
  (List.range (N+1)).all fun n =>
    (List.range (M+1)).all fun m => decide (legal s t n m)

variable {N M : ℕ}

theorem sound (hk : 0 < k) (hs : 0 < s) (h : checked s t N M)
    (a : n ≤ N) (b : m ≤ M) : Pays k s t n m := by
  simp only [checked,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  suffices aux : ∀ z i j, i+j < z → i ≤ N → j ≤ M → Pays k s t i j from
    aux (n+m+1) n m (by omega) a b
  intro z
  induction z with
  | zero => intro i j p; omega
  | succ z rec =>
    intro i j p hi hj
    apply step hk hs (h i (by omega) j (by omega))
    intro u v g r l
    exact rec u v (by omega) (g.trans hi) (r.trans hj)

theorem interval (hk : 0 < k) (hs : 0 < s) (h : checked s t N N)
    (hn : 0 < n) (hm : 0 < m) (a : n ≤ N) (b : m ≤ N) :
    ((t n m).v:ℝ) / s ≤ F k n m ∧ F k n m ≤ 1 - ((t m n).v:ℝ) / s := by
  have p : (0:ℝ) < s := by exact_mod_cast hs
  have low (i j : ℕ) (u : i ≤ N) (v : j ≤ N) : ((t i j).v:ℝ) / s ≤ F k i j := by
    rw [div_le_iff₀ p,mul_comm]
    exact sound hk hs h u v
  exact ⟨low n m a b,by linarith only [low m n b a,flip k hn hm]⟩

#print axioms interval
end DoubleSix.Envelope
