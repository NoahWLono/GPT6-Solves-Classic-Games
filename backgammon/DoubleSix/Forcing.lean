import DoubleSix.Progress
namespace DoubleSix.Rules

theorem dominating (l : List Result) (hne : l ≠ []) :
    ∃ r ∈ l, ∀ t ∈ l, noWorse r.1 t.1 := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨x, by simp [noWorse]⟩
    obtain ⟨y,hy,all⟩ := ih e
    by_cases p : noWorse x.1 y.1
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simp [noWorse]
      · have q := all t ht
        unfold noWorse at *
        constructor
        · omega
        · intros; omega
    · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · unfold noWorse at *
        constructor
        · omega
        · intros; omega
      · exact all t ht

theorem moves_exist (b : Board) (d e : Nat) : ∃ r, r ∈ moves b d e := by
  have ds : ∃ ds, ds ∈ orders d e := by
    unfold orders; split <;> exact ⟨_,List.mem_cons_self⟩
  obtain ⟨ds,hd⟩ := ds
  have m : ([],b) ∈ (orders d e).flatMap (paths b) :=
    List.mem_flatMap.mpr ⟨ds,hd,(paths_iff _ _ _ _).mpr (.nil _ _)⟩
  obtain ⟨r,hr,maximal⟩ := dominating _ (List.ne_nil_of_mem m)
  refine ⟨r,List.mem_filter.mpr ⟨hr,List.all_eq_true.mpr ?_⟩⟩
  exact fun t ht => decide_eq_true (maximal t ht)

def finished (b : Board) : Prop := ¬active b.1 ∨ ¬active b.2

/-- The dice can force a finished board in at most k turns, regardless
of all player choices. Here it suffices to prescribe doubles only. -/
inductive Forces : Nat → Board → Prop
| done {k b} (h : finished b) : Forces k b
| step {k b} (d : Nat) (hd : 1 ≤ d ∧ d ≤ 6)
    (h : ∀ r ∈ moves b d d, Forces k r.2.swap) : Forces (k+1) b

theorem Forces.weaken {k b} (h : Forces k b) (m : Nat) : Forces (k+m) b := by
  induction h with
  | done h => exact .done h
  | @step k b d hd h ih =>
    rw [show k+1+m=k+m+1 by omega]
    exact .step d hd ih

theorem swap_good {b : Board} (g : good b) : good b.swap :=
  fun l r => (g r l).symm

theorem still {b : Board} (h : ¬ready b) (r : Result) (m : r ∈ moves b 3 3) :
    r.2 = b := by
  obtain ⟨ds,hd,pr⟩ := ((moves_iff _ _ _ _).mp m).1
  simp [orders] at hd
  subst ds
  rcases r with ⟨tr,z⟩
  change Prefix b [3,3,3,3] tr z at pr
  cases pr with
  | nil => rfl
  | more a _ => exact False.elim (h ⟨3,by decide,_,a⟩)

theorem progress_result {b : Board} {d : Nat} {r : Result}
    (g : good b) (ev : progressDie d) (m : r ∈ moves b d d) : good r.2.swap := by
  obtain ⟨ds,hd,pr⟩ := ((moves_iff _ _ _ _).mp m).1
  simp [orders] at hd
  subst ds
  apply swap_good
  exact good_prefix pr (by simpa using ev) g

theorem force_progress {n : Nat} {b : Board} (v : Valid 15 b) (g : good b)
    (bound : total b < n) : Forces (2*n) b := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    by_cases stop : finished b
    · exact .done stop
    have go (x : Board) (vx : Valid 15 x) (gx : good x)
        (tx : total x < n+1) (readyX : ready x) : Forces (2*n+1) x := by
      obtain ⟨d,ev,p,allow⟩ := readyX
      refine .step d ⟨allow.1,allow.2.1⟩ ?_
      intro r hr
      exact ih (valid_swap (turn_valid vx hr)) (progress_result gx ev hr)
        (Nat.lt_of_lt_of_le (forced_drop hr allow ev ev) (Nat.le_of_lt_succ tx))
    have a : active b.1 := Classical.byContradiction fun h => stop (.inl h)
    have o : active b.2 := Classical.byContradiction fun h => stop (.inr h)
    by_cases can : ready b
    · exact (go b v g bound can).weaken 1
    · refine .step 3 (by decide) ?_
      intro r hr
      rw [still can r hr]
      exact go _ (valid_swap v) (swap_good g)
        (by simpa [total,Nat.add_comm] using bound) ((can_progress v a o g).resolve_left can)

theorem force_good {b : Board} (v : Valid 15 b) (g : good b) : Forces 2642 b :=
  force_progress (n:=1321) v g (Nat.lt_succ_of_le (initial_bound v))

end DoubleSix.Rules
