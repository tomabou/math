import GMP.Panels.VirtualGroups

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

open GMP.Shell.Siblings

def firstMeta (x : Node n m) := readAt h.pack.1.1 (firstId (num x))

theorem first_meta (x : Node n m) : h.firstMeta x = readAt h.rawSlots (num x) := by
  have lt : firstId (num x) < 2*h.rawSlots.size := by
    rw [h.slot_count]
    exact Nat.mul_lt_mul_of_pos_left (raw_main (x := x) rfl) (by decide)
  rw [firstMeta,readAt,h.prepared.rows.contents _ lt,GMP.Shell.entry_first]
  rfl

theorem unit_decode (hit : (h.firstMeta x).kind = 3) :
    ∃ J j, h.present (.inl J) j ∧ h.scanned J j x ∧
      (h.firstMeta x).zeroId = h.zeroRow J j := by
  rw [h.first_meta] at hit
  obtain ⟨v,e⟩ := h.slot_cover (r := num x) (by rw [h.slot_count]; exact raw_main (x := x) rfl)
    (by rw [hit]; decide)
  rw [← e,h.at_slot,h.record_kind] at hit
  rcases v with z|⟨J|p,j,_|y,l,u⟩ <;> simp [species] at hit
  obtain rfl : y = x := Names.injective e
  rw [h.first_meta,h.scanned_slot l u]
  exact ⟨J,j,l,u,(h.record_fields J j (some _)).2.2⟩

theorem eligible_iff (live : h.present (.inl J) j) (x : Node n m) :
    eligible h.pack.1.1 (h.zeroRow J j) (firstId (num x)) = true ↔
      h.copy (.inl J) j (some x) := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨hit,eq⟩
    obtain ⟨K,i,l,e,g⟩ := h.unit_decode (x := x) hit
    have same := g.symm.trans eq
    have z : h.zeroSlot K i = h.zeroSlot J j :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) same
    obtain ⟨rfl,rfl⟩ := h.zero_inj l.2.1 l.2.2 live.2.1 live.2.2 z
    exact e
  intro u
  have e : h.firstMeta x = h.record (.inl J) j (some x) :=
    (h.first_meta x).trans (h.scanned_slot live u)
  exact ⟨(congrArg GMP.Shell.Meta.kind e).trans
      (h.record_kind (.inr ⟨.inl J,j,some x,live,u⟩)),
    (congrArg zeroId e).trans (h.record_fields J j _).2.2⟩

theorem series_eq (live : h.present (.inl J) j) (b : Bool) :
    (h.series (.inl J) j b).map Fin.val =
    (GMP.Shell.Siblings.order h.pack.1.1 a.scans (h.zeroRow J j)).map (· + b.toNat) := by
  have test : eligible h.pack.1.1 (h.zeroRow J j) ∘ (firstId ∘ (@num m n)) =
      fun x => decide (h.copy (.inl J) j (some x)) := by
    funext x
    exact Bool.eq_iff_iff.mpr ((h.eligible_iff live x).trans decide_eq_true_iff.symm)
  simp only [GMP.Shell.Siblings.order,h.itinerary_copy,List.map_map,List.filter_map,test,
    series,copiesAt,List.map_cons]
  refine congrArg₂ List.cons (h.zero_loc live) ?_
  apply List.map_congr_left
  intro x mx
  have u := of_decide_eq_true (List.mem_filter.mp mx).2
  exact h.loc_value live u b

end GMP.Panels.FrozenChart
