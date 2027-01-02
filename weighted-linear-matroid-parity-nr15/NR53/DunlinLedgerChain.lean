import NR53.WideLabLedgerLogCost

/-! The product of restored leaf maps is taken in list order. Each leaf is used once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

def chain (B : Base V n) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : V → Act F n) : List V → Op
  | [] => LinearEquiv.refl _ _
  | g::v => ((U g).trans ((D g).op (B.axis g))).trans (chain B U D v)

theorem chain_append (B : Base V n) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : V → Act F n) (l l' : List V) :
    chain B U D (l++l') = (chain B U D l).trans (chain B U D l') := by
  induction l with
  | nil => rfl
  | cons g v ih => rw [List.cons_append,chain,chain,ih];rfl

end NR53.Wedge.Spin.Deferred.Ledger
