import GMP.Panels.DayAdvance
import GMP.Panels.ResidueRelabel
import GMP.Panels.Shell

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

noncomputable def Draft.signal {h : FrozenChart G s t k a} (d : h.Draft) :=
  h.encoding d.group d.key true

def Draft.input {h : FrozenChart G s t k a} (d : h.Draft) :=
  h.inlet d.group d.step

noncomputable def Draft.output {h : FrozenChart G s t k a} (d : h.Draft) :=
  h.outlet d.group d.step d.signal

/-- A finite collection of occupied group slots and source indices.
The collection is freely indexed until its determinant forces a prefix. -/
structure Sheet (h : FrozenChart G s t k a) (I R : Type) where
  slot : I → h.Draft
  origin : R → ↥h.roots

namespace Sheet

variable {h} {I R J S : Type} (p : h.Sheet I R)

noncomputable def frame : V I R → h.Terminal
  | inl i => (p.slot i).input
  | inr (inl i) => (p.slot i).output
  | inr (inr z) => h.supply (p.origin z).val

def Covers (p : h.Sheet I R) (q : h.Sheet J S) : Prop :=
  (∀ i, ∃ j, q.slot j = p.slot i) ∧ (∀ r, ∃ s, q.origin s = p.origin r)

variable {p} {q : h.Sheet J S}

theorem Covers.frame (le : p.Covers q) (i : V I R) : ∃ j, q.frame j = p.frame i := by
  rcases i with i|(i|r)
  · obtain ⟨j,eq⟩ := le.1 i
    exact ⟨inl j,congrArg Draft.input eq⟩
  · obtain ⟨j,eq⟩ := le.1 i
    exact ⟨inr (inl j),congrArg Draft.output eq⟩
  obtain ⟨s,eq⟩ := le.2 r
  exact ⟨inr (inr s),congrArg (fun x : ↥h.roots => h.supply x.val) eq⟩

variable [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

def Regular (p : h.Sheet I R) (A : h.Plate) :=
  (A.submatrix p.frame p.frame).det ≠ 0

noncomputable def residual (p : h.Sheet I R) :=
  Residue.after h.plate p.frame

variable {A : h.Plate}

theorem Regular.injective (good : p.Regular A) : Function.Injective p.frame :=
  Residue.unique good

theorem Regular.row (good : p.Regular A) (i : V I R) : ∃ j, A (p.frame i) (p.frame j) ≠ 0 :=
  Residue.incident good i

theorem Regular.occupied (good : p.Regular A) {i j : I}
    (same : (p.slot i).group = (p.slot j).group)
    (step : (p.slot i).step = (p.slot j).step) : i = j := by
  have eq : p.frame (inl i) = p.frame (inl j) := by
    rw [frame,frame,Draft.input,Draft.input,same,step]
  exact inl.inj (good.injective eq)

theorem Regular.root (good : p.Regular A) : Function.Injective p.origin := by
  intro r s e
  have eq : p.frame (inr (inr r)) = p.frame (inr (inr s)) := by rw [frame,frame,e]
  exact inr.inj (inr.inj (good.injective eq))

end Sheet
end GMP.Panels.FrozenChart
