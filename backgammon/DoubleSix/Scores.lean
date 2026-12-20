import DoubleSix.Affine

/-! Application to the single-scoring match endgame, including Crawford. -/
namespace DoubleSix.Scores
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Late

noncomputable def only : Terms Unit where
  canOffer _ _ := false
  accepted _ _ := ()
  pass _ _ := 0
  win p _ _ := sign p

noncomputable def signed (v : Position) (p : Bool) := value _ (game only) (v,p,())

/-- Interpolate linearly between the signed rewards of a win and a loss
for the maximizing player, whenever neither side has a live cube. -/
theorem interpolate {C : Type} [Fintype C] (r : Terms C) (c : C)
    (disabled : ∀ p, r.canOffer p c = false) {u w : ℝ} (order : w ≤ u)
    (win : ∀ p z, Off z → r.win p c z.2 = if p then w else u)
    (v : Position) (h : Off v.val) (p : Bool) :
    value _ (game r) (v,p,c) = ((u-w)/2) * signed v p + (u+w)/2 := by
  apply no_cube (r:=r) (t:=only) (a:=(u-w)/2) (b:=(u+w)/2)
    (by linarith) c () disabled (fun _ => rfl) _ v h p
  intro q z hz
  rw [win q z hz]
  cases q <;> norm_num [only,sign] <;> ring

theorem decisive {C : Type} [Fintype C] (r : Terms C) (c : C)
    (disabled : ∀ p, r.canOffer p c = false)
    (win : ∀ p l, r.win p c l = sign p)
    (v : Position) (h : Off v.val) (p : Bool) :
    value _ (game r) (v,p,c) = signed v p := by
  have e := interpolate r c disabled (by norm_num : (-1:ℝ) ≤ 1)
    (fun q z _ => win q z.2) v h p
  norm_num at e
  exact e

theorem accepted {k : ℕ} (pos : 0 < k) (v : Position) (h : Off v.val) (p : Bool) :
    matchValue k Post.score (v,p,Post.paid pos) = signed v p :=
  decisive (Post.gameTerms k) _ (Post.no_offer pos) (Post.paid_win pos) v h p

theorem trailer {k : ℕ} (pos : 0 < k) (v : Position) (h : Off v.val) :
    matchValue k Post.score (v,false,none) = min 0 (signed v false) := by
  rw [Post.always_double pos v h,accepted pos v h]

def pre : Cube.Score := ⟨Post.score.away,false⟩

theorem flag : Cube.crawford pre := by decide

theorem nextTie : Cube.nextScore pre false 1 = ⟨fun _ => 1,true⟩ := by
  simp only [Cube.nextScore,flag,decide_true,pre,Post.score,Bool.false_or]
  congr 1
  funext p; cases p <;> rfl

theorem old_award (k : ℕ) (p : Bool) :
    settle (fresh k) pre p 1 = if p then -1 else 0 := by
  cases p
  · rw [settle,if_neg (by decide),if_neg (by decide),nextTie]
    exact Exchange.match_fair k 1 true
  · simp [settle,pre,Post.score,sign]

theorem crawford (k : ℕ) (v : Position) (h : Off v.val) (p : Bool) :
    matchValue k pre (v,p,none) = (signed v p - 1)/2 := by
  let r := matchLayer k pre (settle (fresh k) pre)
  have disabled (t : Bool) : r.canOffer t none = false := by
    simp [r,matchLayer,layer,flag]
  have award (q : Bool) (z : Board) (off : Off z) :
      r.win q none z.2 = if q then -1 else 0 := by
    simp only [r,matchLayer,layer,multiplier off,decode,Cube.stake,Cube.center,
      pow_zero,mul_one]
    exact old_award k q
  change value _ (game r) _ = _
  rw [interpolate r none disabled (by norm_num : (-1:ℝ) ≤ 0) award v h p]
  ring

theorem one_away (k : ℕ) (used : Bool) (v : Position) (h : Off v.val) (p : Bool) :
    matchValue k ⟨fun _ => 1,used⟩ (v,p,none) = signed v p := by
  unfold matchValue
  apply decisive
  · intro q
    simp [matchLayer,layer,decode,Cube.stake,Cube.center]
  · intro q y
    have m : 1 ≤ Cube.factor y false Cube.center := by
      unfold Cube.factor; split_ifs <;> decide
    simp [matchLayer,layer,decode,Cube.stake,Cube.center,settle]
    all_goals simp [Cube.center] at m
    all_goals split_ifs <;> first | omega | rfl
  · exact h

#print axioms interpolate
#print axioms one_away
#print axioms crawford
#print axioms trailer
end DoubleSix.Scores
