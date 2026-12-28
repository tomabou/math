import GMP.Panels.VirtualSeries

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
variable {b c : Bool} {r w : Row n m}

noncomputable def chief (r : Row n m) :=
  match h.unpack r with
  | some (.inr d) => h.loc d.group d.step (second r) none
  | _ => r

noncomputable def order (r : Row n m) :=
  match h.unpack r with
  | some (.inr d) => h.series d.group d.step (second r)
  | _ => [r]

def same (r w : Row n m) := h.chief r = h.chief w

def readyAt (g : h.Group) (j : ℕ) (b : Bool) :=
  h.present g j ∧ (b = true → h.indexLevel g j = k+1)

theorem ready (read : h.unpack r = some (.inr d)) :
    h.readyAt d.group d.step (second r) :=
  ⟨d.live,(h.unpack_iff.mp read).1⟩

theorem loc_read (t : h.readyAt g j b) (e : h.copy g j q) :
    h.unpack (h.loc g j b q) = some (.inr ⟨g,j,q,t.1,e⟩) := by
  have u := h.loc_eq ⟨g,j,q,t.1,e⟩ b
  change h.loc g j b q = _ at u
  rw [u]
  exact h.unpack_pos t.2

theorem loc_side (live : h.present g j) (e : h.copy g j q) :
    second (h.loc g j b q) = b := by
  have u := h.loc_eq ⟨g,j,q,live,e⟩ b
  exact (congrArg second u).trans (h.position_side _ b)

theorem loc_rank (t : h.readyAt g j b) (e : h.copy g j q) :
    h.rank (h.loc g j b q) = h.indexLevel g j :=
  h.rank_of (h.loc_read t e)

theorem at_loc (read : h.unpack r = some (.inr d)) :
    h.loc d.group d.step (second r) d.key = r :=
  (h.loc_eq d (second r)).trans (h.unpack_iff.mp read).2

theorem chief_of (read : h.unpack r = some (.inr d)) :
    h.chief r = h.loc d.group d.step (second r) none := by
  rw [chief,read]

theorem loc_chief (t : h.readyAt g j b) (e : h.copy g j q) :
    h.chief (h.loc g j b q) = h.loc g j b none := by
  rw [h.chief_of (h.loc_read t e),h.loc_side t.1 e]

theorem order_loc (t : h.readyAt g j b) (e : h.copy g j q) :
    h.order (h.loc g j b q) = h.series g j b := by
  rw [order,h.loc_read t e,h.loc_side t.1 e]

theorem order_chief (r : Row n m) : h.order (h.chief r) = h.order r := by
  cases read : h.unpack r with
  | none => rw [chief,read]
  | some v =>
    cases v with
    | inl => rw [chief,read]
    | inr d =>
      rw [h.chief_of read,h.order_loc (h.ready read) (h.copy_none _ _),order,read]

theorem same_order (same : h.same r w) : h.order r = h.order w := by
  rw [← h.order_chief r,← h.order_chief w,same]

theorem mem_order : w ∈ h.order r ↔ h.same r w := by
  have self (r : Row n m) : r ∈ h.order r := by
    rw [order]
    rcases u : h.unpack r with _|z|d
    · exact List.mem_singleton_self _
    · exact List.mem_singleton_self _
    exact List.mem_map.mpr ⟨d.key,h.copiesAt_mem.mpr d.exit,h.at_loc u⟩
  refine ⟨?_,fun same => (h.same_order same).symm ▸ self w⟩
  intro m
  rw [order] at m
  rcases read : h.unpack r with _|z|d <;> rw [read] at m
  · exact (List.mem_singleton.mp m) ▸ rfl
  · exact (List.mem_singleton.mp m) ▸ rfl
  obtain ⟨q,e,rfl⟩ := List.mem_map.mp m
  exact (h.chief_of read).trans (h.loc_chief (h.ready read) (h.copiesAt_mem.mp e)).symm

theorem order_nodup (r : Row n m) : (h.order r).Nodup := by
  rw [order]
  rcases h.unpack r with _|z|d
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  exact h.series_simple d.live _

end GMP.Panels.FrozenChart

