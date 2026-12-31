import NR53.WindowRounds
import NR53.RapidMove
import NR53.PrefixCost

/-! The final signed leaf prices are recoverable in one pass over scalar stack headers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {Z : I → Depot F} {D : I → ℝ}

def leaf (z : Depot F) : Mem ℤ :=
  tab 0 (axes z) fun i =>
    let j := z.1.1.1.2.1 i
    (z.2 i).cash i (if j < axes z then j else i) (z.1.1.2 i)

theorem leaf_exact (a : Rounds.Summed z) :
    Quotes.Exact (axes z) (start z 0) (leaf (control z)) := by
  intro i
  let j := currentPin (axes z) (start z 0) i
  have l : (if z.1.1.1.2.1 i.val < axes z then z.1.1.1.2.1 i.val else i.val) = j.val := by
    simp only [j,currentPin]
    change _ = (if h : z.1.1.1.2.1 i.val < axes z then
      (⟨z.1.1.1.2.1 i.val,h⟩ : Fin (axes z)) else i).val
    split <;> simp_all
  rw [leaf,tab_in _ _ (show i.val < axes (control z) from i.isLt)]
  change (thinPile (z.2 i.val)).cash i.val
    (if z.1.1.1.2.1 i.val < axes z then z.1.1.1.2.1 i.val else i.val) (z.1.1.2 i.val) = _
  rw [l]
  exact (a i.val i.isLt).cash_eq j (z.1.1.2 i.val)

theorem paid_leaf (Z : I → Depot F) (a : Budget D) (d : ∀ i, (axes (Z i):ℝ) ≤ D i) :
    Paid F Z (fun i => leaf (Z i)) D := by
  have y := Fixed.var (F:=F) (X:=Depot F)
  have x := Fixed.var (F:=F) (X:=Depot F × ℕ)
  have w := x.fst.fst.fst.fst
  have j := w.snd.fst.get x.snd
  have g := (j.lt w.fst.fst).by_test j x.snd
  exact y.fst.fst.fst.fst.fst.payTab (.int 0)
    (Pile.fixed_cash (x.fst.snd.get x.snd) x.snd g (x.fst.fst.fst.snd.get x.snd)) Z a d

end Window

end NR53.Branched
