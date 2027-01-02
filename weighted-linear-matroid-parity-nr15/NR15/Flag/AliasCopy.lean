import NR15.Flag.MixPaid
import NR15.Flag.MixColor
import NR15.Flag.MixBin
/-! Copying a disjoint set of arm names at the entrance to a chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix.Relabel
open NR53 NR15.Run NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι X : Type} {T : ι → ℝ}

variable {P R : Reg F N} {a b : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}
    {f : Mem ℕ} {I : Ids}

def first (a b : Shelf) (f : Mem ℕ) (G : Grid F) :=
  let W := fun i j => G i (f j)
  paint a b W W G

def second (a b : Shelf) (f : Mem ℕ) (G : Grid F) :=
  let W := fun i j => G (f i) j
  paint b a W W G

def copy (a b : Shelf) (f : Mem ℕ) (G : Grid F) :=
  second (union a b) b f (first a b f G)

def tests (I : Ids) (b : Shelf) (f : Mem ℕ) (G : Grid F) :=
  Tile.paste I (get b false) (fun i j => G i (f j)) G

theorem copied (ia : Indexed a P) (ib : Indexed b R)
    (join : Indexed (union a b) (P ⊔ R))
    (old : Covers B P P G) (clear : Away P b) (src : ∀ c i u, R c i u → P c (f i) u) :
    Covers B (P ⊔ R) (P ⊔ R) (copy a b f G) := by
  have a₁ : Covers B P (P ⊔ R) (first a b f G) := by
    refine (old.right_quiet clear).add_right ?_
    apply written ia.records ib.records ia.aligned ib.aligned
    · exact fun i u h j v e => old false i u h _ v (src _ _ _ e)
    exact fun i u h j v e => old true i u h _ v (src _ _ _ e)
  refine (a₁.left_quiet clear).add_left ?_
  apply written ib.records join.records ib.aligned join.aligned
  · exact fun i u h j v e => a₁ false _ u (src _ _ _ h) j v e
  exact fun i u h j v e => a₁ true _ u (src _ _ _ h) j v e

theorem copied_test (h : i ∈ Tile.names I) (w : member b false j) :
    tests I b f G i j = G i (f j) := by
  rw [tests,Tile.value,ite_eq_left ⟨h,w⟩]

theorem outside (w : ¬ member b false j) : tests I b f G i j = G i j := by
  rw [tests,Tile.value,ite_eq_right (fun h => w h.2)]

end NR15.Flag.Aux.Mix.Relabel
