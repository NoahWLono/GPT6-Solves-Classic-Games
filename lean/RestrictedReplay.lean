import WireCoverage
import TraceArena

namespace ClassicGames.Retrograde

variable {S : Type}

/-- A finite, successor-closed slice may be certified independently of all
    the other positions in an arena, without changing game-theoretic values
    of positions in that slice. -/
def subMoves (g : Arena S) (domain : S → Prop)
    (closed : ∀ s t, domain s → t ∈ g.moves s → domain t)
    (s : {s // domain s}) : List {t // domain t} :=
  (g.moves s.val).attach.map fun t => ⟨t.val,closed s.val t.val s.property t.property⟩

theorem subMoves_project (g : Arena S) (domain : S → Prop) (closed : ∀ s t, domain s → t ∈ g.moves s → domain t)
    (s : {s // domain s}) :
    (subMoves g domain closed s).map Subtype.val = g.moves s.val := by
  simp [subMoves]

def subArena (g : Arena S) (domain : S → Prop)
    (closed : ∀ s t, domain s → t ∈ g.moves s → domain t) : Arena {s // domain s} where
  moves := subMoves g domain closed
  terminal s := g.terminal s.val
  nonempty s h := by
    obtain ⟨t,ht⟩ := g.nonempty s.val h
    have hj : t ∈ (subMoves g domain closed s).map Subtype.val := by
      rw [subMoves_project]; exact ht
    obtain ⟨u,hu,_⟩ := List.mem_map.mp hj
    exact ⟨u,hu⟩

def subTable (c : Table S) (domain : S → Prop) : Table {s // domain s} :=
  ⟨fun s => c.label s.val, fun s => c.rank s.val⟩

theorem checked_sub_valid (g : Arena S) (c : Table S) (domain : S → Prop) (closed : ∀ s t, domain s → t ∈ g.moves s → domain t)
    (checked : ∀ s, domain s → checkAt g c s = true) :
    Valid (subArena g domain closed) (subTable c domain) := by
  have lift (s : {s // domain s}) (t : S) (ht : t ∈ g.moves s.val) :
      ∃ u, u ∈ (subArena g domain closed).moves s ∧ u.val = t := by
    have hj : t ∈ ((subArena g domain closed).moves s).map Subtype.val := by
      change _ ∈ (subMoves g domain closed s).map Subtype.val
      rw [subMoves_project]; exact ht
    exact List.mem_map.mp hj
  have project (s t : {s // domain s}) (ht : t ∈ (subArena g domain closed).moves s) :
      t.val ∈ g.moves s.val := by
    rw [← subMoves_project g domain closed s]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  constructor
  · intro s v ht
    change g.terminal s.val = some v at ht
    simpa [checkAt, ht, subTable] using checked s.val s.property
  · intro s ht hw
    change g.terminal s.val = none at ht
    change c.label s.val = .win at hw
    have h := checked s.val s.property
    simp [checkAt, ht, hw, List.any_eq_true, and_assoc] at h
    obtain ⟨t, hm, hl, hr⟩ := h
    obtain ⟨u, hu, he⟩ := lift s t hm
    exact ⟨u, hu, by simpa [subTable,he] using hl, by simpa [subTable,he] using hr⟩
  · intro s ht hl t hm
    change g.terminal s.val = none at ht
    change c.label s.val = .loss at hl
    have h := checked s.val s.property
    simp [checkAt, ht, hl, List.all_eq_true] at h
    exact h t.val (project s t hm)
  · intro s ht hd
    change g.terminal s.val = none at ht
    change c.label s.val = .draw at hd
    have h := checked s.val s.property
    simp [checkAt, ht, hd, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨⟨t,hm,hDraw⟩,hNoLoss⟩ := h
    obtain ⟨u, hu, he⟩ := lift s t hm
    exact ⟨⟨u,hu,by simpa [subTable,he] using hDraw⟩,fun v hv => hNoLoss v.val (project s v hv)⟩

theorem replay_classifies (g : Arena S) (c : Table S) (domain : S → Prop) (closed : ∀ s t, domain s → t ∈ g.moves s → domain t)
    (checked : ∀ s, domain s → checkAt g c s = true)
    (s : S) (hs : domain s) :
    (c.label s = .win ↔ Forces g .win s) ∧
    (c.label s = .loss ↔ Forces g .loss s) ∧
    (c.label s = .draw ↔ ¬ Forces g .win s ∧ ¬ Forces g .loss s) := by
  have hmap := forces_of_projection (subArena g domain closed) g Subtype.val
    (fun _ => rfl) (subMoves_project g domain closed)
  have hg := classification (checked_sub_valid g c domain closed checked) ⟨s,hs⟩
  simpa [subTable,hmap] using hg

#print axioms replay_classifies
end ClassicGames.Retrograde
