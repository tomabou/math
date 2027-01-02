import NR53.HistoryEnd
import NR53.BasisJobs

/-! A pair toggle mask in a full-basis chart has no dummy
coordinates. Consequently an arbitrary selected basis is
tested by one principal submatrix of the original chart. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical Ordinary Reprice
variable {F : Type} [Field F] {r p : ℕ} {w : Fin p → ℤ}
  {A : Mat F r p} {J K : Selection p} {a : Roster} {o : FullOrder J r a}
  {x : Data F} {Q : Finset (Label r p)}

def axisMap (o : FullOrder J r a) : Fin p × Bool ≃ Fin (count a) :=
  (((Reprice.index r p).symm).prodCongr (Equiv.refl _)).trans o.place

end NR53.Phys
