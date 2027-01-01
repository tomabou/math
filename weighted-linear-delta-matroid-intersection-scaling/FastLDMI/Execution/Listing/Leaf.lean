import FastLDMI.Execution.Listing.Operand
import FastLDMI.Execution.Subcall.Code

/-! # Operands for direct calls and for the successful branch of a decoder -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

def expr (f : A → Pulse B) : Body A B where
  Arg := A
  act x := ⟨_,f x⟩
  run x y l := y = (f x).val ∧ l = input x

theorem cover_expr (f : A → Pulse B) : Covers (expr f) (direct f) := by
  constructor
  · rintro x y l ⟨h,e⟩
    rw [e]
    exact ⟨h,rfl⟩
  · rintro x y t ⟨h,e⟩
    exact ⟨input x,⟨h,rfl⟩,e.symm⟩
  · exact fun ⦃_ _ _ _ _⦄ u v => ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩

def decode (f : A → Pulse (Option B)) : Body A B where
  Arg := A
  act x := ⟨_,f x⟩
  run x y l := (f x).val = some y ∧ l = input x

theorem cover_decode (f : A → Pulse (Option B)) : Covers (decode f) (accepted f) := by
  constructor
  · rintro x y l ⟨h,e⟩
    rw [e]
    exact ⟨h,rfl⟩
  · rintro x y t ⟨h,e⟩
    exact ⟨input x,⟨h,rfl⟩,e.symm⟩
  · exact fun ⦃_ _ _ _ _⦄ u v =>
      ⟨Option.some.inj (u.1.symm.trans v.1),u.2.trans v.2.symm⟩

end
end FastLDMI.Listing
