import GMP.Panels.Schedule.Owners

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

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit


theorem name_at (read : h.unpack r = some v) : firstName r.val = 2*h.slotId v := by
  have e := congrArg Fin.val (h.unpack_iff.mp read).2
  change 2*h.slotId v + (second r).toNat = r.val at e
  rw [second_nat] at e
  unfold firstName
  omega

theorem name_info (on : h.allocatedRow r) :
    readAt h.pack.1.1 (firstName r.val) = h.word r := by
  obtain ⟨v,f,e⟩ := h.row_cover on
  have read := h.unpack_iff.mpr ⟨f,e⟩
  rw [h.name_at read,h.word_of read]
  exact h.read_word (h.printed_primary v)

theorem owner_iff_name (i : ℕ) :
    r ∈ Commit.covers h.lists i ↔ firstName r.val ∈ GMP.Shell.Closures.members h.pack.1.1 i := by
  have eq : r ∈ Commit.covers h.lists i ↔ ∃ b, r ∈ h.owned i b := by
    simp [Commit.covers,lists,Bool.exists_bool]
  rw [eq]
  constructor
  · rintro ⟨b,mem⟩
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    have even := (of_decide_eq_true (List.mem_filter.mp m).2).1
    rw [h.owned_fits m b]
    have k : firstName (x+b.toNat) = x := by
      unfold firstName
      cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
    rwa [k]
  intro m
  refine ⟨second r,List.mem_map.mpr ⟨_,m,?_⟩⟩
  apply Fin.ext
  rw [h.owned_fits m,second_nat]
  unfold firstName
  omega

end GMP.Panels.FrozenChart
