import NR15.Tier.UcMoney
import NR15.Tier.UaProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → Camp F} {u₀ : ι → Sparse.Stage F}
  {s₁ : ι → ℕ → Camp F} {t₁ : ι → ℕ → ℕ}
set_option maxHeartbeats 1200000


theorem recovered {e₀ : ι → ℕ} {Z : ι → Cabinet F}
    (labels peers : ι → Mem ℕ) (lib : ι → Vault.Library F)
    (good : ∀ i, Vault.Good (n₀ i) (a₀ i) (lib i) (Z i).2)
    (t : ∀ i, Vault.rounds (lib i) ≤ 2*b₀ i)
    (v : ∀ i, b₀ i ≤ hours (a₀ i) (e₀ i))
    (p : ∀ i, 0 < n₀ i)
    (h : ∀ i, Terminal.Licensed (n₀ i) (a₀ i) (Z i))
    (g : ∀ i, Glaze.Uniform (n₀ i) (a₀ i) (Z i)) :
    Paced F (fun i => (labels i,peers i,(Uncut.thin (Z i)).1,lib i))
      (fun i => Terminal.dispatch (n₀ i) (a₀ i) (labels i) (peers i) (Z i))
      (fun i => money (n₀ i) (a₀ i) (e₀ i)) (fun i => logFactor (n₀ i)) := by
  let T := fun i => money (n₀ i) (a₀ i) (e₀ i)
  let Q := fun i => logFactor (n₀ i)
  have l := (Page.cap_build lib n₀ a₀ Z good).mono
    (fun i => cost_le (good i).size (t i) (v i))
  have y : Paced F lib (fun i => cap (n₀ i) (a₀ i) (Z i)) T Q :=
    Page.bound_delay l 12004 (fun i => hours_log (p i) (h i).rows
      ((t i).trans (Nat.mul_le_mul_left _ (v i))))
  have a := Paced.input (F:=F) (T:=T) (Q:=Q)
    (a:=fun i => (labels i,peers i,(Uncut.thin (Z i)).1,lib i))
  have c := (a.snd.snd.fst.pair (a.snd.snd.snd.seq y)).congr
    (fun i => (Glaze.thin_smooth (g i)).symm)
  have d := a.fst.pair (a.snd.fst.pair c)
  exact (d.thenPaid ((Terminal.final_pay (fun i => Glaze.license (h i)) labels peers).mono
    (fun i => rate_money ..))).congr (fun i => Glaze.dispatch ..)

end NR15.Small.Screen.Dual.Forecast.Sprint
