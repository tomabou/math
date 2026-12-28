import GMP.Panels.VirtualRead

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

def itinerary (_h : FrozenChart G s t k a) := Frozen.Scans.order t.vl (Tree.capacity n m)

def scanBefore (_h : FrozenChart G s t k a) (x y : Node n m) :=
  (config G.matrix s).rank t x < (config G.matrix s).rank t y

theorem itinerary_mem : x ∈ h.itinerary ↔ t.Listed x := Frozen.Scans.covers h.ok x

theorem itinerary_copy : a.scans.toList = h.itinerary.map num := by
  rw [h.scans,Frozen.Scans.output,List.toList_toArray]
  rfl

theorem itinerary_nodup : h.itinerary.Nodup := Frozen.Scans.once h.ok.1.1.good _

include h in
theorem slot_order : SlotOrder t := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact (StageData.trace (Reverse.input_stage h.hs (2*m+n))
    (Reverse.setup_bank (Nat.le_add_right _ _)) tr).1

theorem itinerary_sorted : h.itinerary.Pairwise h.scanBefore := by
  have places := h.ok.1.1.places
  have same {x : Node n m} {p : ℕ} (hit : x ∈ t.vl.bucket p) :
      (config G.matrix s).rank t x = p*(t.bound+1)+t.pos x := by
    change (config G.matrix s).height t x * _ + _ = _
    rw [(places.slots p _ hit).2]
  rw [itinerary,Frozen.Scans.order,List.pairwise_flatMap]
  constructor
  · intro p _
    apply ((h.slot_order p).and (h.ok.1.1.good.nodup p)).imp_of_mem
    intro x y mx my pair
    rw [scanBefore,same mx,same my]
    exact Nat.add_lt_add_left
      (lt_of_le_of_ne pair.1 (fun eq => pair.2 (places.pos _ _
      (places.slots _ _ mx).1 (places.slots _ _ my).1 eq))) _
  apply List.pairwise_lt_range.imp
  intro p q pq x mx y my
  rw [scanBefore,same mx,same my]
  have bound := h.ok.2.2.1.tracked.table.budget x (places.slots _ _ mx).1
  have le := Nat.mul_le_mul_right (t.bound+1) pq
  rw [Nat.succ_mul] at le
  omega

end GMP.Panels.FrozenChart
