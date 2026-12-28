import GMP.Panels.SheetDecode
import GMP.Panels.SheetPrefix
import GMP.Panels.SheetExposed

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

open UMP.Shell.Chain

namespace Sheet

variable {h} {I R I' R' : Type} [Fintype I] [Fintype I'] {p : h.Sheet I R} {q : h.Sheet I' R'}

noncomputable def proposal (p : h.Sheet I R) : UMP.Selection m :=
  univ.filter fun a =>
    ∃ i, (p.slot i).step = p.height (p.slot i).group ∧ a ∈ (p.slot i).payload

theorem proposal_iff {a : Fin m} :
    a ∈ p.proposal ↔
      ∃ i, (p.slot i).step = p.height (p.slot i).group ∧ a ∈ (p.slot i).payload := by
  simp only [proposal,mem_filter,mem_univ,true_and]

theorem local_part {a : Fin m} {g : h.Group} :
    a ∈ part h.group p.proposal g ↔ a ∈ p.proposal ∧ h.group a = g := by
  simp only [Face.Stair.part,Face.Stair.block,mem_inter,mem_filter,mem_univ,true_and]

theorem quiet (p : h.Sheet I R) {g : h.Group} (eq : p.height g = 0) :
    part h.group p.proposal g = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a mem
  obtain ⟨q,s⟩ := local_part.mp mem
  obtain ⟨i,last,hit⟩ := proposal_iff.mp q
  rw [← Draft.inside hit,s,eq] at last
  exact (p.slot i).live.2.1.ne' last

variable [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Regular.part_at (reg : p.Regular h.plate) {i : I}
    (last : (p.slot i).step = p.height (p.slot i).group) :
    part h.group p.proposal (p.slot i).group = (p.slot i).payload := by
  ext a
  rw [local_part,proposal_iff]
  constructor
  · rintro ⟨⟨j,prev,hit⟩,s⟩
    have group := (Draft.inside hit).symm.trans s
    have same := reg.occupied group (prev.trans ((congrArg p.height group).trans last.symm))
    rw [←same]
    exact hit
  exact fun hit => ⟨⟨i,last,hit⟩,Draft.inside hit⟩

theorem Regular.size (reg : p.Regular h.plate) :
    Face.Stair.size h.group p.proposal = p.height := by
  funext g
  by_cases eq : p.height g = 0
  · rw [Face.Stair.size,p.quiet eq,eq,card_empty]
  obtain ⟨i,rfl,last⟩ := p.tallest (Nat.pos_of_ne_zero eq)
  rw [Face.Stair.size,reg.part_at last,Draft.amount (reg.exposed last),last]

theorem Regular.signal (reg : p.Regular h.plate) {i : I}
    (last : (p.slot i).step = p.height (p.slot i).group) :
    (p.slot i).signal = h.last (p.slot i).group (part h.group p.proposal (p.slot i).group) := by
  rw [reg.part_at last]
  exact Draft.terminal (reg.exposed last)

theorem Regular.card (reg : p.Regular h.plate) :
    p.proposal.card = Fintype.card I := by
  have e := Shell.slots h.group p.proposal
  rw [reg.size] at e
  exact e.symm.trans (Fintype.card_congr (Equiv.ofBijective p.place reg.place_bij)).symm

end Sheet
end GMP.Panels.FrozenChart
