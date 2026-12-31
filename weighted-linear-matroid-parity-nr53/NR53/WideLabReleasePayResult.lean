import NR53.WideLabReleaseInput

/-! Pay for the directory and the true run-wise contact product from the same execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}

open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}

open Postorder.Split Contacts.Remap
variable {U : Copy F} {D : Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

open Runs.Short Nested
theorem paid_result (P : ProductSpec F δ (fun n b => b ≤ n)) (h : 2 < δ)
    (v : ι → Labeled F) (g : ∀ i, Runs.Short.Sound (v i).1.1 (v i).2.1 (v i).2.2) :
    Paid F v (fun i => (packRuns (v i).1 (v i).2.1,Fast.spans (v i).1.1 (v i).2.1 (v i).2.2))
      (fun i => reconstruction δ (v i).1.1 (v i).2.1) := by
  let T := fun i => reconstruction δ (v i).1.1 (v i).2.1
  let X : ι → Issue F := fun i => ((v i).1.1,(v i).2)
  have l := fun i => room_reconstruct h.le (v i).1.1 (v i).2.1
  have e := Paid.input (F:=F) (a:=v) (T:=T)
  have y : Paid F v X T := e.fst.fst.pair e.snd
  have t := y.seq ((pay_tape X g).mono (fun i => (l i).2.1))
  have p := y.seq ((pay_blocks P h X g).mono (fun i => (l i).1))
  have c := y.seq (((trim_pay X).seq (Shrink.pay_table _)).mono (fun i => (l i).2.2.1))
  have w := (((y.fst.fst.fst.snd.pair (c.pair t)).pair p).pair e.fst.snd.fst.snd.fst).pair e.fst.snd
  exact w.pair (y.seq ((Fast.paid_spans X).mono (fun i => (l i).2.1)))

end NR53.Wedge.Spin.Deferred.Ledger.Restore
