import DoubleSix.Late

/-! The trailer at two-away against one-away after Crawford can always
offer at center if both sides have borne off. Covers arbitrary contact. -/
namespace DoubleSix.Post
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Transport
open DoubleSix.Late
open Filter Topology Function

-- Player zero is the trailer.
def score : Cube.Score := ⟨fun t => if t then 1 else 2,true⟩

noncomputable def gameTerms (k : ℕ) := matchLayer k score (settle (fresh k) score)

variable {k : ℕ} (pos : 0 < k)

def paid (pos : 0 < k) : Capped k := some (⟨0,pos⟩,true)

theorem equal : Cube.nextScore score false 1 = ⟨fun _ => 1,true⟩ := by
  simp only [Cube.nextScore,score,Bool.true_or]
  congr 1
  funext p; cases p <;> rfl

theorem tie (k : ℕ) : settle (fresh k) score false 1 = 0 := by
  rw [settle,if_neg (by decide),if_neg (by decide),equal]
  exact Exchange.match_fair k 1 true

theorem offered (k : ℕ) (p : Bool) :
    (gameTerms k).canOffer p none = (decide (0 < k) && !p) := by
  cases p <;> simp [gameTerms,matchLayer,layer,eligible,decode,Cube.center,
    Cube.stake,score,Cube.crawford]

theorem no_offer (p : Bool) : (gameTerms k).canOffer p (paid pos) = false := by
  cases p <;> simp [gameTerms,matchLayer,layer,eligible,paid,decode,Cube.stake,score]

theorem take : (gameTerms k).accepted false none = paid pos := by
  change accept false none = _
  rw [accept,dif_pos (show (decode (none : Capped k)).exponent < k from pos)]; rfl

theorem pass (k : ℕ) : (gameTerms k).pass false none = 0 := tie k

theorem paid_win (p : Bool) (l : Side) :
    (gameTerms k).win p (paid pos) l = sign p := by
  have m : 1 ≤ Cube.factor l false (decode (paid pos)) := by
    unfold Cube.factor; split_ifs <;> decide
  have z : 0 < Cube.stake (decode (paid pos)) := pow_pos (by decide) _
  have h : Cube.stake (decode (paid pos)) = 2 := rfl
  change settle _ _ _ _ = _
  apply Eq.trans (settle.eq_def _ _ _ _)
  rw [if_neg (by exact Nat.ne_of_gt (Nat.mul_pos z m)),if_pos]
  rw [h]
  unfold score; dsimp only; split <;> omega

theorem centered (k : ℕ) (p : Bool) (z : Board) (h : Off z) :
    (gameTerms k).win p none z.2 = if p then -1 else 0 := by
  simp only [gameTerms,matchLayer,layer,multiplier h,decode,Cube.stake,Cube.center,
    pow_zero,mul_one]
  cases p
  · exact tie k
  · simp [settle,score,sign]

def Upper (pos : 0 < k) (x : State (Capped k) → ℝ) :=
  ∀ b : Position, Off b.val → ∀ p, x (b,p,none) ≤ 0 ∧
    x (b,p,none) ≤ x (b,p,paid pos)

noncomputable def op (k : ℕ) := T _ (game (gameTerms k))

theorem paid_roll (x : State (Capped k) → ℝ) (b : Position) (p : Bool) :
    op k x (b,p,paid pos) = roll (gameTerms k) x b p (paid pos) := by
  rw [op,formula,no_offer,if_neg (by decide)]

theorem trailer (x : State (Capped k) → ℝ) (b : Position) :
    op k x (b,false,none) =
      max (roll (gameTerms k) x b false none) (min 0 (op k x (b,false,paid pos))) := by
  rw [op,formula,offered,pass,take pos,formula,no_offer]
  simp only [pos,decide_true,Bool.not_false,Bool.and_self,if_true,Bool.false_eq_true,if_false]

theorem preserve {x : State (Capped k) → ℝ} (h : Upper pos x) : Upper pos (op k x) := by
  intro b live p
  have l : roll (gameTerms k) x b p none ≤ 0 :=
    Late.nonpos live p none (fun z hz => by rw [centered k p z hz]; split <;> norm_num)
      (fun a ha => (h a ha _).1)
  have u : roll (gameTerms k) x b p none ≤ op k x (b,p,paid pos) := by
    rw [paid_roll]
    apply Late.compare live
    · intro z w
      rw [centered k p z w,paid_win]
      cases p <;> norm_num [sign]
    · exact fun a ha => (h a ha _).2
  cases p
  · rw [trailer pos]
    exact ⟨max_le l (min_le_left _ _),max_le u (min_le_right _ _)⟩
  · have f : op k x (b,true,none) = roll (gameTerms k) x b true none := by
      rw [op,formula,offered]; simp
    rw [f]
    exact ⟨l,u⟩

theorem upper : Upper pos (matchValue k score) := by
  have inv (n : ℕ) : Upper pos ((op k)^[n] 0) := by
    induction n with
    | zero => exact fun _ _ _ => ⟨le_rfl,le_rfl⟩
    | succ n ih => rw [iterate_succ_apply']; exact preserve pos ih
  have conv := Stochastic.block_converges (contraction _ (game (gameTerms k))) 0
  intro b live p
  have h (n : ℕ) : Upper pos (((op k)^[2651])^[n] 0) := by
    rw [← iterate_mul]; exact inv _
  have centeredLimit := tendsto_pi_nhds.mp conv (b,p,none)
  have paidLimit := tendsto_pi_nhds.mp conv (b,p,paid pos)
  exact ⟨le_of_tendsto centeredLimit (Eventually.of_forall fun n => (h n b live p).1),
    le_of_tendsto_of_tendsto centeredLimit paidLimit
      (Eventually.of_forall fun n => (h n b live p).2)⟩

theorem always_double (b : Position) (h : Off b.val) :
    matchValue k score (b,false,none) = min 0 (matchValue k score (b,false,paid pos)) := by
  apply le_antisymm
  · exact le_min (upper pos b h false).1 (upper pos b h false).2
  · have e := trailer pos (matchValue k score) b
    have fixed : op k (matchValue k score) = matchValue k score := equation _ _
    rw [fixed] at e
    nth_rw 1 [e]
    exact le_max_right _ _

#print axioms always_double
end DoubleSix.Post
