import GMP.Panels.RegistryRead

/-!
# Constant-cost update of the permutation and its inverse
-/

namespace GMP.Panels.Registry

open GMP.Cost Colors

abbrev Writes := (ℕ × ℕ) × (ℕ × ℕ)

def overwrite (z : Array ℕ × Writes) : Run (Array ℕ) :=
  Cost.bind (edit (z.2.2,z.1) z.2.1.1 z.2.1.2) fun t =>
  Cost.write t.2 t.1.1 t.1.2

def exchange (z : Palette × Writes) : Run Palette :=
  let i := z.2.1.1
  let j := z.2.1.2
  let x := z.2.2.1
  let y := z.2.2.2
  Cost.bind (frame overwrite ((z.1.2,(x,j),y,i),z.1.1,(i,y),j,x)) fun t =>
  frame overwrite (t.2,t.1)

theorem overwrite_checked : Checked Bit overwrite := by certify_cost

theorem exchange_checked : Checked Bit exchange := by
  certify_cost [Checked.frame (W := Array ℕ × Writes) overwrite_checked,
    Checked.frame (W := Array ℕ) overwrite_checked]

theorem exchange_eq (a : Palette) (i j x y : ℕ) :
    exchange (a,(i,j),x,y) = (swapValues a i j x y,7) := by rfl

end GMP.Panels.Registry

