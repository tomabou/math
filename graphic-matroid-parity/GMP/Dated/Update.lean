import GMP.Dated.Atlas
import GMP.Quick.Fast

/-!
# Updating the daily coordinates and the constant-cost rank reader
-/

namespace GMP.Dated

open GMP.Panels GMP.Cost GMP.Queries
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Current (F : Thick.Device W Data) :=
  Thick.ShelfDay W F.D F.Y × Tour.Quick.State × Press.Roll W

abbrev Pinned (F : Thick.Device W Data) := Thick.ShelfDay W F.D F.Y × Press.Roll W

def delay (F : Thick.Device W Data) (u : Vault.Loaded F × F.Y) : Pinned F × Data :=
  (((u.1.2.2,u.2),u.1.2.1),u.1.1)

def release (F : Thick.Device W Data) (y : Pinned F × Tour.Quick.State) : Current F :=
  (y.1.1,y.2,y.1.2)

def quick (F : Thick.Device W Data) (u : Vault.Loaded F × F.Y) : Run (Current F) :=
  let y := frame Tour.Quick.prepare.run (delay F u)
  (release F y.1,y.2)

def update (F : Thick.Device W Data) (x : ℕ × Vault.Loaded F) : Run (Current F) :=
  Cost.bind (Vault.refresh F x) (quick F)

theorem delay_move (F : Thick.Device W Data) : Move Bit (delay F) := by
  unfold delay
  certify_cost

theorem release_move (F : Thick.Device W Data) : Move Bit (release F) := by
  unfold release
  certify_cost

theorem quick_checked (F : Thick.Device W Data) : Checked Bit (quick F) :=
  .output (.input (delay_move F) (.frame Tour.Quick.prepare.checked)) (release_move F)

theorem update_checked (F : Thick.Device W Data) : Checked Bit (update F) :=
  .pipe (Vault.refresh_checked F) (quick_checked F)

variable {F : Thick.Device W Data} {v : Data} {roll : Press.Roll W}
  {kit : Thick.Kit W F.D} {t : ℕ} {z : F.Y}

theorem update_eq
    (eq : (F.prepare.run (Vault.today kit roll t v)).1 = (Vault.today kit roll t v,z)) :
    update F (t,v,roll,kit) =
      (((kit,z),(Tour.Quick.prepare.run v).1,roll),
        (F.prepare.run (Vault.today kit roll t v)).2 + (Tour.Quick.prepare.run v).2 + 1) := by
  rw [update,Vault.refresh_eq eq]
  rfl

end GMP.Dated
