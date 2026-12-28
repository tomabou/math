import GMP.Panels.Schedule.Receipts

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

namespace Bag

variable {h} (B : h.Bag)

open Commit GMP.Shell.Close
open scoped symmDiff

namespace LedgerOK

variable {B} {ε : Bool} {L : Ledger} (paid : B.LedgerOK ε L)
include paid


theorem contributes (y : Fin m) (i : ℕ) :
    y ∈ contribution h.value a.positions L i ↔
      y ∈ B.proposal ∧ ∃ J : h.Peak, h.group y = .inl J ∧ h.topID J = i := by
  by_cases e : ∃ J : h.Peak, i = h.topID J
  · obtain ⟨J,rfl⟩ := e
    rw [paid.effect_at]
    simp only [Face.Stair.part,Face.Stair.block,mem_inter,mem_filter,mem_univ,true_and]
    exact and_congr_right fun _ =>
      ⟨fun g => ⟨J,g,rfl⟩,fun ⟨K,g,id⟩ => (h.id_inj id) ▸ g⟩
  push Not at e
  rw [contribution,paid.other i e,ite_eq_right (by decide : ¬ 0 < vacant.1)]
  exact iff_of_false (notMem_empty y) fun ⟨_,J,_,eq⟩ => e J eq.symm

theorem aggregate (y : Fin m) (i : ℕ) :
    y ∈ effects h.value a.positions L i ↔
      y ∈ B.proposal ∧ ∃ J : h.Peak, h.group y = .inl J ∧ h.topID J < i := by
  induction i with
  | zero => simp [effects,combine]
  | succ i ih =>
    unfold effects at *
    rw [combine,mem_symmDiff,ih,paid.contributes]
    cases e : h.group y with
    | inr p => simp
    | inl J =>
      simp only [inl.injEq,exists_eq_left']
      by_cases mem : y ∈ B.proposal
      · simp only [mem,true_and]
        omega
      simp [mem]

end LedgerOK

end Bag

end GMP.Panels.FrozenChart

