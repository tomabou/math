import NR53.PageProgram
import NR53.PageWidth

/-! The cost of generating a page is charged to the same tree region as the subsequent query. The ambient row count does not multiply its own heavy columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
variable {z : Region}
theorem area_le (e : x.n ≤ z.N) (b : (x.slice true true).1 ≤ z.a)
    (r : x.start true ≤ z.c+3) (w : x.start false ≤ z.d+3) :
    area x ≤ 16 * (areaAt z.a z.c z.d z.N:ℝ) := by
  obtain ⟨p,q,t,_,_⟩ := z.shape
  have upper := Nat.mul_le_mul (show x.start true ≤ 3*(z.c+1) by omega)
    (show x.span false ≤ 3*z.N by have := length_cap x false;omega)
  have lower := Nat.mul_le_mul b w
  have b : (x.n+2) + x.start true*x.span false + (x.slice true true).1*x.start false ≤
      16 * areaAt z.a z.c z.d z.N := by
    unfold areaAt
    nlinarith [Nat.zero_le (z.a*z.d),Nat.zero_le (z.c*z.N)]
  unfold area
  exact_mod_cast b

variable [DecidableEq F] {I : Type*}

end NR53.Packing
