import NR53.WideLabAgendaOrder

/-! The number of merged endpoints is bounded by the sum of the two source counts. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Agenda
open Finset Matrix Skew Branched Columns
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}

variable {x : Files} {a : Plan}

open Pack Postorder.Split Contacts.Remap.Runs
local notation "pt" => Postorder.Split.cut
variable {α β : Strip} {d v : Table} {L : Layout}

variable {μ : Strip} {q i : ℕ}

theorem Routing.count_le (v : Routing L α β) :
    (combined L α β).1 ≤ α.table.1 + β.table.1 := by
  let a := marks α.count α.boundary
  let b := marks β.count β.boundary
  have y : marks L.total (edgeBit L α β) ⊆
      a.image L.dest ∪ b.image (fun i => L.dest (α.count+i)) := by
    intro i h
    obtain ⟨g,e⟩ := mem_filter.mp h
    have u := mem_range.mp g
    rw [edgeBit,tab_in _ _ u,priorBit] at e
    obtain ⟨m,w⟩ := v.fromAt i u
    rw [v.length] at m
    split at e
    next p => exact mem_union_left _ (mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_range.mpr p,e⟩,w⟩)
    next p =>
      refine mem_union_right _ (mem_image.mpr ⟨L.origin i-α.count,?_,?_⟩)
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩
      · rwa [Nat.add_sub_of_le (not_lt.mp p)]
  simp only [combined,Strip.table,parts_count]
  exact (card_le_card y).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

end NR53.Wedge.Spin.Deferred.Ledger.Agenda
