import NR53.WideLabReleasePayResult
import NR53.RestartCopy

/-! The physical board and postorder request use the same delay table and row-address guide. -/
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

open Nested
namespace Input

structure Invoice (δ : ℝ) (i : Input F) (t : ℝ) : Prop where
  post : Script.Invoice δ i.2.2.1 t
  label : linear i.1 ≤ t
  cost : reconstruction δ i.tag.1.1 i.tag.2.1 ≤ t

theorem pay (P : ProductSpec F δ (fun n b => b ≤ n)) (h : 2 < δ)
    (a : ι → Input F) (g : ∀ i, (a i).Ready)
    (q : ∀ i, Invoice δ (a i) (cost i)) :
    Paid F a (fun i => (a i).result) cost := by
  let u := fun i => (a i).2.2
  have b := Paid.input (F:=F) (a:=a) (T:=cost)
  have y := b.snd.snd.seq (Script.paid_unpack P h u (fun i => (q i).post)
    (fun i => (g i).correct) (fun i => (g i).width))
  have x := b.snd.snd.seq (Script.paid_guide P h u (fun i => (q i).post)
    (fun i => (g i).correct) (fun i => (g i).width))
  have z : Paid F a (fun i => (a i).file) cost :=
    b.fst.pair ((b.snd.fst.pair b.snd.snd.fst.snd.snd).pair y)
  have t := z.seq ((pay_copy _).mono (fun i => (q i).label))
  have r : Paid F a (fun i => (a i).tag) cost :=
    t.pair (b.snd.snd.fst.fst.snd.fst.pair x)
  exact r.seq ((paid_result P h _ (fun i => (g i).sound)).mono (fun i => (q i).cost))

end Input

end NR53.Wedge.Spin.Deferred.Ledger.Restore
