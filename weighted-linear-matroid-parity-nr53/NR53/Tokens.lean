import NR53.Loom

/-! Scalar address identities for the four kinds of pairs. -/
set_option autoImplicit false
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type}
namespace Loom
variable (x : Loom F)

theorem at_row (j : ℕ) (a : j < x.b) (b : Bool) :
    x.rowToken (2*j+leg b) =
      if b then (false,x.ids.2 j) else (true,(x.2.2.1 (x.ids.2 j)).1) := by
  have h : 2*j+leg b < 2*x.b := by cases b <;> simp [leg] <;> omega
  rw [rowToken,ite_eq_left h,show (2*j+leg b)/2 = j by cases b <;> simp [leg]; omega]
  cases b <;> simp [leg,Nat.add_mod]

theorem at_group (j : ℕ) (a : j < x.h) (b : Bool) :
    x.rowToken (2*(x.b+j)+leg b) = (false,x.a+(2*j+leg b)) := by
  have t : leg b < 2 := by cases b <;> simp [leg]
  rw [rowToken,ite_eq_right (by omega),ite_eq_left (by unfold k; omega),
    show 2*(x.b+j)+leg b-2*x.b = 2*j+leg b by omega]

theorem at_unit (i : ℕ) (h : 2*x.k ≤ i) :
    x.rowToken i = (true,x.2.2.2.2 (i-2*x.k)) := by
  rw [rowToken,ite_eq_right (by unfold k at h; omega),ite_eq_right (by omega)]

theorem at_axis (j : ℕ) (h : j < x.a) (b : Bool) :
    x.colToken (2*(x.k+j)+leg b) =
      if b then (false,x.a+(x.2.2.1 j).2.2)
      else if (x.2.2.1 j).2.1 then (false,j) else (true,(x.2.2.1 j).1) := by
  have t : leg b < 2 := by cases b <;> simp [leg]
  simp only [colToken,show (2*(x.k+j)+leg b)/2-x.k = j by omega,h,↓reduceIte]
  cases b <;> simp [leg,Nat.add_mod]

theorem at_pure (j : ℕ) (b : Bool) :
    x.colToken (2*(x.k+x.a+j)+leg b) = (true,x.2.2.2.1 (2*j+leg b)) := by
  have t : leg b < 2 := by cases b <;> simp [leg]
  simp only [colToken,show (2*(x.k+x.a+j)+leg b)/2-x.k = x.a+j by omega,
    show ¬x.a+j < x.a by omega,↓reduceIte,
    show 2*(x.k+x.a+j)+leg b-2*x.k-2*x.a = 2*j+leg b by omega]

end Loom
end NR53.Rack
