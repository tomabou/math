import GMP.Panels.RegistryRead

/-!
# Identity maps in the two direction tables
-/

namespace GMP.Panels.Registry

open GMP.Cost

def selfCell (x : Bool × ℕ) : Run ℕ := ret x.2

def mapping := Cost.table selfCell 0

def identity (n : ℕ) : Run Palette :=
  Cost.bind (frame mapping (n,false,n)) fun t =>
  frame mapping (t.2,false,t.1)

theorem mapping_checked : Checked Bit mapping :=
  table_checked .bit .index (p := selfCell) (by certify_cost) _

theorem identity_checked : Checked Bit identity := by
  certify_cost [Checked.frame (W := ℕ) mapping_checked,
    Checked.frame (W := Array ℕ) mapping_checked]

theorem identity_cost (n : ℕ) : (identity n).2 = 7+14*n := by
  simp [identity,mapping,frame,table_cost,selfCell,ret]
  omega

theorem identity_spec (n : ℕ) : Palette.Fits (Equiv.refl (Fin n)) (identity n).1 := by
  have spec := table_spec selfCell 0 false n
  exact ⟨spec.1,spec.1,fun i => spec.2.2 _ i.isLt,fun i => spec.2.2 _ i.isLt⟩

end GMP.Panels.Registry

