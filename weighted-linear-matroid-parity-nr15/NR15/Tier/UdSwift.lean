import NR15.Tier.UcTour
import NR53.TieLabBlockSolver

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


def Swift (solver : Sparse.Input F → Sparse.Stage F) :=
  ∀ ⦃n a t e : ℕ⦄ ⦃x : Sparse.Input F⦄ ⦃w : Sparse.Stage F⦄,
    Tour n a x w t → 0 < n → t ≤ hours a e → solver x = w

theorem exists_swift (F : Type) [Field F] [DecidableEq F] :
    ∃ solver : Sparse.Input F → Sparse.Stage F, Swift solver := by
  let I := {z : (ℕ × ℕ × ℕ × ℕ) × Sparse.Input F × Sparse.Stage F //
    Tour z.1.1 z.1.2.1 z.2.1 z.2.2 z.1.2.2.1 ∧ 0 < z.1.1 ∧
      z.1.2.2.1 ≤ hours z.1.2.1 z.1.2.2.2}
  obtain ⟨p,C,D,t⟩ := paced_tour (fun i : I => i.val.2.1)
    (n₀:=fun i => i.val.1.1) (a₀:=fun i => i.val.1.2.1)
    (b₀:=fun i => i.val.1.2.2.1) (e₀:=fun i => i.val.1.2.2.2)
    (u₀:=fun i => i.val.2.2) (fun i => i.property.1)
    (fun i => i.property.2.2) (fun i => i.property.2.1)
  refine ⟨fun x => (p.run 0 x).val,?_⟩
  intro n a b e x w h v l
  let i : I := ⟨((n,a,b,e),x,w),h,v,l⟩
  exact (t i 0 _ (Nat.zero_le _) le_rfl).1

def fitsJump (x : Sparse.Input F) :=
  ∀ i < x.file.width, x.2.2 i ≤ x.file.table.2 i + 8

def speed (x : Sparse.Input F) (n : ℕ) :=
  Radius.widthDiff (fun i : Fin n => x.file.table.2 i.val) (fun i => x.2.2 i.val)

def Permit (n a : ℕ) (x : Sparse.Input F) (w : Sparse.Stage F) :=
  fitsJump x → ∃ t, Tour n a x w t ∧ t ≤ hours a (speed x n)

end NR15.Small.Screen.Dual.Forecast.Sprint

namespace NR53.Repair.Actual.Forest
open Classical
open NR15.Small.Screen.Dual.Forecast.Sprint
variable {F : Type} [Field F] [DecidableEq F]

def HotSolves (solver : Sparse.Input F → Sparse.Stage F) :=
  ∃ fast old, Swift fast ∧ Solves old ∧
    ∀ x, solver x = (if fitsJump x then fast x else old x)

end NR53.Repair.Actual.Forest
