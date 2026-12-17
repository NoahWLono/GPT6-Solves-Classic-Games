import Wire

namespace ClassicGames.Checkers.Wire
open Retrograde

/-- Read-only sorted dependency. Entire raw certificate is audited
independently before the cache is used. Loading checks shape and order. -/
structure FlatRows where
  bytes : ByteArray
  size : Nat

def flatKey (f : FlatRows) (i : Nat) : Nat :=
  let offset := 12+12*i
  read32 f.bytes offset + 2^32*read32 f.bytes (offset+4)

def flatTag (f : FlatRows) (i : Nat) : Nat := read32 f.bytes (20+12*i)

def loadFlatKings (data : ByteArray) : Except String FlatRows := do
  unless data.size ≥ 12 && read32 data 0 == 0x58494843 && read32 data 4 == 0x324b4843 &&
      read32 data 8 == 5 && (data.size-12)%12 == 0 do
    throw "invalid CHIX five-king dependency"
  let rows : FlatRows := ⟨data,(data.size-12)/12⟩
  let mut prev := 0
  for i in [:rows.size] do
    let key := flatKey rows i
    unless prev < key && flatTag rows i % 4 != 3 do throw s!"invalid CHIX row {i}"
    prev := key
  return rows

def flatFind (f : FlatRows) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let candidate := flatKey f mid
      if candidate == key then some mid else
      if candidate < key then flatFind f key fuel (mid+1) hi
      else flatFind f key fuel lo mid
    else none

theorem flatFind_correct_hit (f : FlatRows) (key : Nat)
    (fuel lo hi hit : Nat) (h : flatFind f key fuel lo hi = some hit) :
    flatKey f hit = key := by
  induction fuel generalizing lo hi with
  | zero => simp [flatFind] at h
  | succ fuel ih =>
    by_cases lt : lo < hi
    · by_cases eq : flatKey f ((lo+hi)/2) = key
      · have hn : (lo+hi)/2 = hit := by simpa [flatFind,lt,eq] using h
        exact hn ▸ eq
      · by_cases hc : flatKey f ((lo+hi)/2) < key
        · exact ih _ _ (by simpa [flatFind,lt,eq,hc] using h)
        · exact ih _ _ (by simpa [flatFind,lt,eq,hc] using h)
    · simp [flatFind,lt] at h

theorem flatFind_complete (f : FlatRows)
    (ordered : ∀ i j, i < j → j < f.size → flatKey f i < flatKey f j)
    (target fuel lo hi : Nat) (ge : lo ≤ target) (lt : target < hi)
    (domain : hi ≤ f.size) (budget : hi-lo < 2^fuel) :
    flatFind f (flatKey f target) fuel lo hi = some target := by
  induction fuel generalizing lo hi with
  | zero => simp at budget; omega
  | succ n ih =>
    let mid := (lo+hi)/2
    have width : lo < hi := by omega
    have hmid : mid < hi := by dsimp [mid]; omega
    rw [Nat.pow_succ] at budget
    by_cases same : mid = target
    · simp only [flatFind,if_pos width]
      change (if flatKey f mid == flatKey f target then some mid else _) = some target
      simp [same]
    · rcases Nat.lt_trichotomy mid target with under|eq|over
      · have seq := ordered mid target under (by omega)
        have sub : hi-(mid+1) < 2^n := by dsimp [mid] at *; omega
        have claim := ih (mid+1) hi (by omega) lt domain sub
        simpa [flatFind,width,mid,seq,Nat.ne_of_lt seq] using claim
      · contradiction
      · have seq := ordered target mid over (by omega)
        have sub : mid-lo < 2^n := by dsimp [mid] at *; omega
        have claim := ih lo mid ge over (by omega) sub
        simpa [flatFind,width,mid,Nat.ne_of_gt seq,Nat.not_lt.mpr (Nat.le_of_lt seq)] using claim

def flatLookup (f : FlatRows) (key : Nat) : Option Entry := do
  let i ← flatFind f key 64 0 f.size
  let tag := flatTag f i
  let v ← match tag%4 with
    | 0 => some Value.draw
    | 1 => some Value.win
    | 2 => some Value.loss
    | _ => none
  return ⟨v,tag/4,0⟩

#print axioms flatFind_correct_hit
#print axioms flatFind_complete
end ClassicGames.Checkers.Wire
