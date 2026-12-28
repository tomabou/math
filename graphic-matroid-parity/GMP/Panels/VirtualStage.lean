import GMP.Panels.VirtualCover

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}

def altitude (g : h.Group) (j : ℕ) := h.birth g + j

def inAltitude (g : h.Group) (j : ℕ) := 2*k+2 - h.altitude g j

def indexLevel (g : h.Group) (j : ℕ) := min (h.altitude g j) (h.inAltitude g j)

def lowExit (g : h.Group) (j : ℕ) := h.altitude g j ≤ k+1

def floorLevel : h.Tile → ℕ
  | .inl _ => 0
  | .inr d => h.indexLevel d.group d.step

theorem central_band : h.indexLevel g j = k+1 ↔ h.altitude g j = k+1 := by
  unfold indexLevel inAltitude
  omega

theorem index_bounds (live : h.present g j) :
    0 < h.indexLevel g j ∧ h.indexLevel g j ≤ k+1 := by
  have e := h.extent live
  unfold indexLevel inAltitude altitude
  omega

theorem lower (live : h.present g j) : h.altitude g j ≤ h.inAltitude g j ↔ h.lowExit g j := by
  unfold inAltitude lowExit
  have := h.extent live
  unfold altitude
  omega

theorem direct_incoming (p : h.Loose) :
    h.inAltitude (.inr p) 1 = h.level (.inl (p.val,false)) := by
  rw [inAltitude,altitude,h.direct_end]
  have := h.direct_total p
  omega

theorem ordered_props (kind x u y v H j g : ℕ) :
    let r := GMP.Shell.Layout.ordered kind x u y v H j g
    r.level = min v u ∧ (r.entranceHigh = true ↔ v ≤ u) ∧
    r.kind = kind ∧ r.shell = H ∧ r.step = j ∧ r.zeroId = g := by
  dsimp only [GMP.Shell.Layout.ordered]
  split
  · next le => exact ⟨(min_eq_left le).symm,iff_of_true rfl le,rfl,rfl,rfl,rfl⟩
  · next gt => exact ⟨(min_eq_right (le_of_not_ge gt)).symm,iff_of_false Bool.false_ne_true gt,
      rfl,rfl,rfl,rfl⟩

theorem draft_level (d : h.Draft) :
    let r := h.info (.inr d)
    r.level = h.indexLevel d.group d.step ∧
    (r.entranceHigh = true ↔ h.lowExit d.group d.step) := by
  obtain ⟨J|p,j,_|x,live,key⟩ := d
  · simp only [info,record,h.shell_record,← h.lower live]
    exact ⟨(ordered_props _ _ _ _ _ _ _ _).1,(ordered_props _ _ _ _ _ _ _ _).2.1⟩
  · simp only [info,record,h.shell_record,← h.lower live]
    exact ⟨(ordered_props _ _ _ _ _ _ _ _).1,(ordered_props _ _ _ _ _ _ _ _).2.1⟩
  · obtain rfl := h.size_direct live
    simp only [info,record,h.direct_record,← h.lower live,← h.direct_incoming]
    exact ⟨(ordered_props _ _ _ _ _ _ _ _).1,(ordered_props _ _ _ _ _ _ _ _).2.1⟩
  exact False.elim key

theorem info_level (v : h.Tile) : (h.info v).level = h.floorLevel v := by
  cases v with
  | inl => rfl
  | inr d => exact (h.draft_level d).1

theorem floor_bound (v : h.Tile) : h.floorLevel v ≤ k+1 := by
  cases v with
  | inl => exact Nat.zero_le _
  | inr d => exact (h.index_bounds d.live).2

end GMP.Panels.FrozenChart
