import DoubleSix.LoneBundle

/-! Link arbitrary schedules to the full game's continuation values. -/
namespace DoubleSix.Lone.Bundle
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

variable {g : Bundle} {r : Terms Unit} {s : State Unit} {v : State Unit → ℝ}
  {x y : Nat} {d : Roll}

theorem earn (law : g.Law r) (fit : Fits g.grid v) {u : Route} (t : Plays s d)
    (who : t.val = pack 14 u) :
    pay _ v (next r s () d t) = g.move s.2.1 u := by
  obtain ⟨⟨yp,hy⟩,fin,ok⟩ := continuation t who
  rw [move_eq]
  by_cases f : finished t.val.2.swap
  · simp only [next,dif_pos f,pay,Sum.elim_inl,id,if_pos (fin.mp f)]
    rw [who]
    exact law.2 _ _ yp hy
  simp only [next,dif_neg f,pay,Sum.elim_inr,if_neg (mt fin.mpr f)]
  rw [fit _ ⟨u.y,u.x,ok f,by simp only [who,pack,board,Prod.swap]⟩]
  simp only [grid,who,pack,board,pad,Prod.swap,List.headD_cons]

theorem turn (law : g.Law r) (pass : g.Passes) (fit : Fits g.grid v)
    (w : s.1.val = board 14 (x,y)) (ok : live x y) (f : d ∈ rolls) :
    fold (pay _ v) (choices r s () d) = g.move s.2.1 (choice x y d) := by
  obtain ⟨⟨t,h⟩,opt⟩ := all_actions r s () d (pay _ v)
  have legal : t.val ∈ moves (board 14 (x,y)) d.1 d.2 := by rw [← w]; exact t.property
  obtain ⟨u,who,pref⟩ := rivals ok (facesOf d f).1 (facesOf d f).2 legal
  have z := opt (chosen w ok f)
  rw [earn law fit _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)] at z
  rw [earn law fit _ who] at h
  rw [h] at z ⊢
  have upper := g.best pass s.2.1 pref
  cases e : s.2.1 <;>
    simp only [e,sign,Bool.false_eq_true,if_true,if_false,neg_one_mul,one_mul] at z upper ⊢ <;>
    linarith only [z,upper]

theorem roll_value (law : g.Law r) (s : State Unit) (u : State Unit → ℝ) :
    T _ (game r) u s =
    (rolls.map fun d => fold (pay _ u) (choices r s () d)).sum / 36 := by
  have none : r.canOffer s.2.1 s.2.2 = false := law.1 _
  simp only [T,game,none,Bool.false_eq_true,if_false,fold,post,Sum.elim_inr]

theorem correct (law : g.Law r) (pass : g.Passes) : Fits g.grid (value _ (game r)) := by
  apply identify g.grid (game r) _ (fun s _ => congrFun (equation _ _) s)
  rintro u fit s ⟨x,y,ok,w⟩
  rw [roll_value law]
  simp only [grid,w,board,pad,List.headD_cons]
  rw [List.map_congr_left (fun _ h => turn law pass fit w ok h)]
  exact g.mean _ ok

theorem attain (law : g.Law r) (pass : g.Passes) : Optimal r := by
  intro s x y d w ok f
  have fit := correct law pass
  rw [turn law pass fit w ok f]
  exact (earn law fit _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)).symm

theorem evaluate_grid (law : g.Law r) :
    ∀ u, Fits g.grid u → ∀ s, inside s → T _ (fixedGame r) u s = g.grid s := by
  rintro u fit s ⟨x,y,ok,w⟩
  change (rolls.map fun d => pay _ u (next r s () d (rule s d))).sum / 36 = _
  simp only [grid,w,board,pad,List.headD_cons]
  have eq : ∀ d ∈ rolls, pay _ u (next r s () d (rule s d)) = g.move s.2.1 (choice x y d) := by
    intro d f
    rw [follows w ok f]
    exact earn law fit _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)
  rw [List.map_congr_left eq]
  exact g.mean _ ok

theorem prescribed (law : g.Law r) :
    Fits g.grid (value _ (fixedGame r)) :=
  identify g.grid (fixedGame r) _ (fun s _ => congrFun (equation _ _) s) (evaluate_grid law)

theorem forced_fit (law : g.Law r) (win : Optimal r) :
    Fits g.grid (value _ (game r)) := by
  apply identify g.grid (fixedGame r)
  · rintro s ⟨x,y,ok,w⟩
    let v := value _ (game r)
    have eq : T _ (fixedGame r) v s = T _ (game r) v s := by
      rw [roll_value law]
      change (rolls.map fun d => pay _ v (next r s () d (rule s d))).sum / 36 = _
      have h : ∀ d ∈ rolls, pay _ v (next r s () d (rule s d)) =
          fold (pay _ v) (choices r s () d) := by
        intro d f
        rw [follows w ok f]
        exact (win w ok f).symm
      rw [List.map_congr_left h]
    exact eq.trans (congrFun (equation _ _) s)
  exact evaluate_grid law

theorem required (law : g.Law r) (win : Optimal r)
    (ok : live x y) (f : d ∈ rolls) (u : Route)
    (m : pack 14 u ∈ moves (board 14 (x,y)) d.1 d.2) (j : Bool) :
    0 ≤ sign j * (g.move j (choice x y d) - g.move j u) := by
  let s : State Unit := (atBoard ok,j,())
  let v := value _ (game r)
  have w : s.1.val = board 14 (x,y) := rfl
  let t : Plays s d := ⟨_,m⟩
  have ag := forced_fit law win
  have cmp := (all_actions r s () d (pay _ v)).2 t
  unfold v at cmp
  rw [win w ok f,earn law ag _ (show t.val = pack 14 u from rfl),
    earn law ag _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)] at cmp
  cases j <;> simp only [s,sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at cmp ⊢ <;>
    linarith only [cmp]

theorem sharp_test (law : g.Law r) : Optimal r ↔ g.Passes := by
  refine ⟨fun win => ?_,attain law⟩
  constructor
  · rw [tilt_test]
    intro j
    let u := choice 13 13 (1,6)
    let v : Route := ⟨[(1,13),(6,12)],6,25⟩
    rw [← g.compare (z:=6) (y:=13) (u:=u) (v:=v) (by decide) rfl rfl rfl rfl]
    exact required law win (x:=13) (y:=13) (d:=(1,6)) (by decide) (by decide) v (by decide +kernel) j
  rw [tilt_test]
  intro j
  let u := choice 10 17 (2,1)
  let v : Route := ⟨[(1,10),(2,9)],7,17⟩
  rw [← g.compare (z:=7) (y:=17) (u:=u) (v:=v) (by decide) rfl rfl rfl rfl]
  exact required law win (x:=10) (y:=17) (d:=(2,1)) (by decide) (by decide) v (by decide +kernel) j

#print axioms correct
#print axioms sharp_test
end
end DoubleSix.Lone.Bundle
