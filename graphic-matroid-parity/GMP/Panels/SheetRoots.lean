import GMP.Panels.Sheet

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

variable {h} {I R I' R' : Type} {p : h.Sheet I R} {q : h.Sheet I' R'}

variable [Fintype R]

noncomputable def spent (p : h.Sheet I R) :=
  univ.image (fun z => (p.origin z).val)

theorem spent_iff {z : Fin n} : z ∈ p.spent ↔ ∃ i, (p.origin i).val = z := by
  simp only [spent,mem_image,mem_univ,true_and]

theorem sub (p : h.Sheet I R) : p.spent ⊆ h.roots := by
  intro z e
  obtain ⟨i,rfl⟩ := spent_iff.mp e
  exact (p.origin i).property

theorem Covers.spent [Fintype R'] (le : p.Covers q) : p.spent ⊆ q.spent := by
  intro z mem
  obtain ⟨i,rfl⟩ := spent_iff.mp mem
  obtain ⟨j,eq⟩ := le.2 i
  exact spent_iff.mpr ⟨j,congrArg Subtype.val eq⟩

def mark (p : h.Sheet I R) (i : R) : ↥p.spent :=
  ⟨(p.origin i).val,spent_iff.mpr ⟨i,rfl⟩⟩

variable [Fintype I] [DecidableEq I] [DecidableEq R] {A : h.Plate}

theorem Regular.mark_bij (reg : p.Regular A) : Function.Bijective p.mark := by
  constructor
  · intro i j eq
    exact reg.root (Subtype.ext (congrArg (fun z : ↥p.spent => z.val) eq))
  rintro ⟨z,mz⟩
  obtain ⟨i,rfl⟩ := spent_iff.mp mz
  exact ⟨i,rfl⟩

theorem Regular.spent_card (reg : p.Regular A) : p.spent.card = Fintype.card R :=
  (Fintype.card_coe p.spent).symm.trans (Fintype.card_congr (Equiv.ofBijective _ reg.mark_bij)).symm

end Sheet
end GMP.Panels.FrozenChart
