import NR53.DunlinLedgerChain
import NR53.SwapRule

/-! Foreign toggles move through the entire ordered product. The proof only needs remote action and support containment. -/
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

variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

theorem chain_toggle (u : ∀ g, Confined (U g) (B.area g)) (d : ∀ g, B.legal g (D g))
    (off : ∀ g ∈ l, ∀ i ∈ X, i ∉ B.area g) (x : Ext F (Fin n → F)) :
    chain B U D l (toggle F X x) = toggle F X (chain B U D l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    have h : WithinAxes ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).inside.chain (d g).held.stays
    have r : Remote ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).remote.chain (d g).held.remote
    rw [chain,LinearEquiv.trans_apply,away_toggle r h (off g (List.mem_cons_self ..)),
      ih (fun k m => off k (List.mem_cons_of_mem _ m))]
    rfl

theorem chain_pass (u : ∀ g, Confined (U g) (B.area g)) (d : ∀ g, B.legal g (D g))
    (p₀ : Confined G L) (off : ∀ g ∈ l, Disjoint L (B.area g)) (x : Ext F (Fin n → F)) :
    chain B U D l (G x) = G (chain B U D l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    have h : WithinAxes ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).inside.chain (d g).held.stays
    have r : Remote ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).remote.chain (d g).held.remote
    rw [chain,LinearEquiv.trans_apply,p₀.commute (off g (List.mem_cons_self ..)) h r,
      ih (fun k m => off k (List.mem_cons_of_mem _ m))]
    rfl

end NR53.Wedge.Spin.Deferred.Ledger
