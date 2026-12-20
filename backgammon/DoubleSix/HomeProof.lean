import DoubleSix.HomeReply

/-! All legal checker alternatives, including ties, in the standard
15-man game. The proof is local to any forward-closed set of pairs. -/
namespace DoubleSix.Endgame.Book
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena DoubleSix.Post
open DoubleSix.Bear (rolls)
open DoubleSix.Transport (roll formula)

variable {w : Book} {e i j : Nat} {p clip : Bool} {b : Position} {r : Roll}

def Later (w : Book) (pos : 0 < e) (b : Position) (j : Nat) :=
  ∀ k, w.known j k → ∀ z : Position, At w.toChart z j k → horizon z.val < horizon b.val →
    w.ResultAt pos z j k

theorem play (pos : 0 < e) (good : w.Check) (known : w.known i j) (v : At w.toChart b i j)
    (dr : r ∈ rolls) (ok : clip = true → p = true) (ih : w.Later pos b j) :
    fold (pay _ (matchValue e score))
      (choices (gameTerms e) (node pos b p clip) (flag pos clip) r) =
        w.mark p (w.target clip i j r) := by
  let s := node pos b p clip
  let eval := fun m : Plays s r => pay _ (matchValue e score)
    (next (gameTerms e) s (flag pos clip) r m)
  have exact_pay (m : Plays s r) (k) (hk : k ∈ w.menu i r) (rep : Repr w.toChart m.val.2.1 k) :
      eval m = w.mark p (w.amount clip j k) := by
    have a := (good.values _ _ known).1 r dr k hk
    exact leaf pos good v dr ok m rep a fun z t l nz => ih k (a.resolve_left nz) z t l
  have u := good.moves i known.1 r dr
  obtain ⟨⟨m,realize⟩,opt⟩ := all_actions (gameTerms e) s (flag pos clip) r
    (pay _ (matchValue e score))
  obtain ⟨k,hk,f⟩ := forward (s:=s) v dr u m
  obtain ⟨⟨l,hl,a⟩,high⟩ := w.chosen (i:=i) (r:=r) clip j (by intro h; rw [h] at hk; contradiction)
  obtain ⟨n,g⟩ := backward (s:=s) v dr u hl
  have lq : eval n = w.mark p (w.target clip i j r) := (exact_pay n _ hl g).trans (congrArg _ a)
  have e1 := opt n
  rw [realize] at e1 ⊢
  change (if p then eval m ≤ eval n else eval n ≤ eval m) at e1
  have e2 := compare (w:=w) p (high k hk)
  rw [← exact_pay m _ hk f,← lq] at e2
  rw [← lq]
  cases p
  · exact le_antisymm e2 e1
  exact le_antisymm e1 e2

def result (w : Book) (clip : Bool) := if clip then w.lead else w.win

theorem before (pos : 0 < e) (good : w.Check) (known : w.known i j) (v : At w.toChart b i j)
    (ok : clip = true → p = true) (ih : w.Later pos b j) :
    matchValue e score (b,p,flag pos clip) = w.mark p (w.result clip i j) := by
  have eq : op e (matchValue e score) = matchValue e score := equation _ _
  have no : (gameTerms e).canOffer p (flag pos clip) = false := by
    cases clip
    · exact no_offer pos _
    rw [ok rfl,flag,if_pos rfl,offered]
    simp
  conv_lhs => rw [← eq,op,formula,no,if_neg (by decide)]
  let trial := fun r => fold (pay _ (matchValue e score))
    (choices (gameTerms e) (node pos b p clip) (flag pos clip) r)
  have f : rolls.map trial = rolls.map (fun r => w.mark p (w.target clip i j r)) := by
    apply List.map_congr_left
    exact fun z hz => play pos good known v hz ok ih
  change (rolls.map trial).sum / 36 = _
  rw [f]
  apply mean
  cases clip
  · exact (good.values _ _ known).2.1
  exact (good.values _ _ known).2.2

theorem sound (pos : 0 < e) (good : w.Check) (known : w.known i j) (v : At w.toChart b i j) :
    w.ResultAt pos b i j := by
  suffices aux : ∀ t i j (b : Position), horizon b.val < t → w.known i j →
      At w.toChart b i j → w.ResultAt pos b i j from
    aux _ i j b (Nat.lt_succ_self _) known v
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro i j b lt h a
    have next : w.Later pos b j := fun k z c y l => ih _ _ c (by omega) z y
    constructor
    · intro p
      exact before (p:=p) (clip:=false) pos good h a (by simp) next
    exact before (p:=true) (clip:=true) pos good h a (fun _ => rfl) next

#print axioms play
#print axioms sound
end DoubleSix.Endgame.Book
