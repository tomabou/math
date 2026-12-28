import GMP.Near.Atlas.Ready
import GMP.Vault.Refresh

/-!
# Temporary transfer of the pivot tape to the atlas

The header, the two marker arrays, the pivot data and the tape move
into the atlas builder. The returned data restores all the fields,
including the tape in its original position in the press.
-/

namespace GMP.Dated

open GMP.Panels GMP.Cost GMP.Queries GMP.Near
open GMP.Tour.History (Data)
open GMP.Reduction.ArrayCode (keep)

variable {W : Type}

abbrev Input (F : Thick.Device W Data) :=
  Registry.Header × Registry.Tools × Pivots.Origin × Vault.Loaded F

abbrev Static := Atlas.Store × Registry.Header × Registry.Tools × Pivots.Origin

abbrev Remnant (F : Thick.Device W Data) :=
  Data × (Thresholds.Book × Press.Kit W × Delta.Room W) × Thick.Kit W F.D

def divide (F : Thick.Device W Data) (x : Input F) : Remnant F × Atlas.Build :=
  let u := x.2.2.2
  let p := x.2.2.1
  ((u.1,(u.2.1.1,u.2.1.2.1,u.2.1.2.2.2),u.2.2),
    (x.2.1,x.1,u.2.1.2.2.1,p.2.1),p.1,p.2.2)

def glue (F : Thick.Device W Data) (y : Remnant F × Atlas.Build × Atlas.Store) :
    Static × ℕ × Vault.Loaded F :=
  let u := y.1
  let p := y.2.1
  ((y.2.2,p.1.2.1,p.1.1,p.2.1,p.1.2.2.2,p.2.2),
    p.1.2.1.2.2,u.1,(u.2.1.1,u.2.1.2.1,p.1.2.2.1,u.2.1.2.2),u.2.2)

def atlas (F : Thick.Device W Data) (x : Input F) : Run (Static × ℕ × Vault.Loaded F) :=
  let z := frame (fun b => Reduction.ArrayCode.keep b (Atlas.prepare b)) (divide F x)
  (glue F z.1,z.2)

theorem divide_move (F : Thick.Device W Data) : Move Bit (divide F) := by
  unfold divide
  certify_cost

theorem glue_move (F : Thick.Device W Data) : Move Bit (glue F) := by
  unfold glue
  certify_cost

theorem atlas_checked (F : Thick.Device W Data) : Checked Bit (atlas F) :=
  .output (.input (divide_move F) (.frame Atlas.checked)) (glue_move F)

end GMP.Dated
