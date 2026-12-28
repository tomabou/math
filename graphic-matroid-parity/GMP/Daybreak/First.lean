import GMP.Daybreak.Mutable
import GMP.Dated.Machine

/-!
# Reusing the row metadata and then preparing day zero
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Held (F : Thick.Device W Data) :=
  Near.Registry.Header × Near.Registry.Tools × (ℕ × Tour.Points) × Vault.Loaded F

def extract (F : Thick.Device W Data) (x : Dated.Input F) : Held F × Meta :=
  let o := x.2.2.1
  ((x.1,x.2.1,(o.1,o.2.2),x.2.2.2),o.2.1)

def restore (F : Thick.Device W Data) (x : Held F × Meta × Epoch.Mutable) :
    Epoch.Mutable × Dated.Input F :=
  let p := x.1.2.2.1
  (x.2.2,x.1.1,x.1.2.1,(p.1,x.2.1,p.2),x.1.2.2.2)

def first (F : Thick.Device W Data) (x : Dated.Input F) :
    Run (Epoch.Mutable × Dated.Result F) :=
  Cost.bind (frame enroll (extract F x)) fun y =>
    frame (Dated.prepare F) (restore F y)

theorem extract_move (F : Thick.Device W Data) : Move Bit (extract F) := by
  unfold extract
  certify_cost

theorem restore_move (F : Thick.Device W Data) : Move Bit (restore F) := by
  unfold restore
  certify_cost

theorem first_checked (F : Thick.Device W Data) : Checked Bit (first F) :=
  .pipe (.input (extract_move F) (.frame enroll_checked))
    (.input (restore_move F) (.frame (Dated.prepare_checked F)))

theorem first_eq (F : Thick.Device W Data) (x : Dated.Input F)
    (same : (enroll x.2.2.1.2.1).1.1 = x.2.2.1.2.1) :
    let a := enroll x.2.2.1.2.1
    let y := Dated.prepare F x
    first F x = ((a.1.2,y.1),a.2+y.2+1) := by
  have back : restore F ( (extract F x).1,(enroll x.2.2.1.2.1).1) =
      ((enroll x.2.2.1.2.1).1.2,x) := by
    simp only [restore,extract,same]
  simp only [first,Cost.bind,frame,show (extract F x).2 = x.2.2.1.2.1 from rfl,back]

end GMP.Daybreak
