import GMP.Panels.PortActual

/-!
# The fixed root table for the recorded pre-hit state

The matrix, its groups, its weights and its cofactor columns are
fixed before selecting an exchange. The contract covers singular
choices, arbitrary dimensions and all choices of released sources.
-/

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

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

open UMP.Shell.Chain

def rootTable := h.ports.matrix (Pf.contact h.grid)

theorem grid_contact (nz : Pf.contact h.grid x y ≠ 0) :
    h.level x + h.level y = 2*k+1 ∧ t.block x ≠ t.block y ∧ Adj t.A x y :=
  h.grid_edge.mp (of_not_not (fun no => nz (Physical.zero no)))

theorem contact_side : Complementary 1 h.side (Pf.contact h.grid) :=
  fun _ _ u => h.side_ne (h.grid_contact u).2.2

theorem root_law : Law h.rootTable := by
  apply h.ports.law _ h.contact_side
  intro i j
  exact (Pf.bit_symmetric h.grid i j).trans ((show ∀ x : Bit, x = -x by decide) _)

theorem root_grade : Complementary (2*k+1) (Layout.stage h.birth (2*k+1)) h.rootTable :=
  h.ports.grade _ (fun _ _ u => (h.grid_contact u).1)

theorem root_side : Complementary 1 (Layout.exterior h.tipColor) h.rootTable :=
  h.ports.bipartite _ h.contact_side

theorem port_eq (sub : D ⊆ h.roots) :
    (Face.Stair.boundary h.rootTable h.last h.group (h.lengths Q) D Q).submatrix
        (Dormant.port (h.lengths Q) D) (Dormant.port (h.lengths Q) D) =
      Pf.pull h.grid (h.columns Q D) := by
  have eq := h.ports.pull (Pf.contact h.grid) (h.point Q D) (h.columns Q D).transpose
      (h.row_argument) (h.row_allowed sub)
  rw [Matrix.transpose_transpose] at eq
  rw [Face.Stair.boundary,Matrix.submatrix_submatrix]
  exact eq

noncomputable def readDet {I E : Type} [DecidableEq I] [Fintype I]
    (B : Face.Stair.Table I E Bit n) (g : Fin m → I) (c : I → UMP.Selection m → E)
    (l : UMP.Selection m → I → ℕ) (D : Finset (Fin n)) (Q : UMP.Selection m) : Bit :=
  (Face.Stair.boundary B c g (l Q) D Q).det

private theorem pulled {I E : Type} [DecidableEq I] [Fintype I]
    (B : Face.Stair.Table I E Bit n) (g : Fin m → I) (c : I → UMP.Selection m → E)
    (l : UMP.Selection m → I → ℕ) (D : Finset (Fin n)) (Q : UMP.Selection m) :
    readDet B g c l D Q =
      ((Face.Stair.boundary B c g (l Q) D Q).submatrix
        (Dormant.port (l Q) D) (Dormant.port (l Q) D)).det :=
  (Matrix.det_submatrix_equiv_self
    (Equiv.ofBijective _ (Dormant.port_bijective (l Q) D)) _).symm

theorem Exact.boundary_eq {h : FrozenChart G s t k a} (d : h.Exact D Q) :
    readDet h.rootTable h.group h.last h.lengths D Q =
      Pf.value t (h.support D Q).vertices := by
  rw [pulled,h.port_eq d.1]
  exact d.root_det

private theorem contract_of_boundary {I E : Type} [DecidableEq I] [Fintype I]
    (B : Face.Stair.Table I E Bit n) (g : Fin m → I) (c : I → UMP.Selection m → E)
    (l : UMP.Selection m → I → ℕ)
    (hl : ∀ Q, l Q = Face.Stair.size g Q)
    {Z : Finset (Fin n)} (init : UMP.Augment.Completed G.matrix s Z)
    (check : ∀ j : ℕ, ∀ W ⊆ Z, (Z \ W).card = 2*j → ∀ Q : UMP.Selection m,
      Q.card = j*(2*k+1) → (UMP.Dictionary.PivotOK init (symmDiff s Q) W ↔
        readDet B g c l (Z \ W) Q ≠ 0)) :
    Contracts B g c init k := by
  rintro j W sub amount Q mass _ rfl
  have r := check j W sub amount Q mass
  rwa [readDet,hl] at r

theorem root_contract : Contracts h.rootTable h.group h.last h.initial k := by
  apply contract_of_boundary (G:=G) h.rootTable h.group h.last h.lengths (fun _ => rfl) h.initial
  intro j W sub amount Q mass
  have exactQ : h.Exact (h.roots \ W) Q := ⟨sdiff_subset,j,amount,mass⟩
  have test := h.pivot_ok (Q := Q) (D := h.roots \ W) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self sub] at test
  exact test.symm.trans (iff_of_eq (congrArg (fun z : Bit => z ≠ 0) exactQ.boundary_eq.symm))

end GMP.Panels.FrozenChart
