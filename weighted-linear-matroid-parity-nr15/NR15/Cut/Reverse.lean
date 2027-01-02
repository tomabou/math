import NR15.Cut.Engine
import NR15.Cut.Read
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}

variable {L : ι → Ids}

variable {s : Mouth.Scale} {y : Mem ℕ} {q₁ : ℕ}
local notation "file₂" => setup n d s κ D p₀ m y false true
open NR15.Root.High.Logbook
def reverse (x : Ship F) (H : ℕ) (u : Grid F × Grid F) :=
  Spur.response x.1.1.1 x.1.1.2 H (packed x) (fun _ => true) false u

section
variable [NeZero n] {μ : Fin n → Prop}
  (h : Hull.Given n d N H Q κ D p₀ μ m)
  (uni : Uniform κ (fun i : Fin n => y i.val))
  (bound : Short H s κ μ (fun i => y i.val))
include h uni bound

theorem allowed :
    Spur.RoutePermit n d N H (size s κ μ (fun i => y i.val)) (packed (file₂)) (fun _ => true) := by
  have a := choice (fun o e => prepared_eq h uni e s false true)
  exact ⟨inferInstance,fun _ => True, Choice.engine a h uni bound⟩

theorem applied {K : Matrix (Fin n) (Fin n) F} {U : Grid F × Grid F}
    (u : Handoff.Twin d n K U) :
    Handoff.Twin d n (Repair.transport
      (drive false (productAt n κ (large s κ μ (fun i => y i.val)))) K)
      (reverse (file₂) H U) := by
  have a := choice (fun o e => prepared_eq h uni e s false true)
  have r := (Choice.engine a h uni bound).apply false u
  rw [a.product h] at r
  exact r
end

end NR15.Cut
