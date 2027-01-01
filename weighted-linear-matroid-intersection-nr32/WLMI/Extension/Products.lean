import WLMI.Extension.Coordinates

/-! # From a table in the sampled field to the coordinate program runs -/
noncomputable section
namespace WLMI.Uniform.Rational
open Scalar Height PivotBits Model
variable {n b t : ℕ} {ι α : Type}
variable (c : Uniform.Ticket (n+1))

attribute [local instance] irreducible

def decoded (n b : ℕ) := (n+1)*(b+n*(3*(n+1)+2+1)+(n+1))

variable {A : Matrix ι α (FieldVec (generator c).b)}

theorem loaded_joint (h : Table (Height.Ticket.gauge (words c) (small c))
    (A.map (restore (generator c).b)) b) (i : ι) (j : α) :
    Joint rational (Components (load (A i j))) (decoded n b) := by
  let U := A.map (restore (generator c).b)
  have h₀ := Height.Ticket.decode (words c) (small c) h
    (Height.Ticket.coordinates_eval (words c))
  apply ((joint_cells _).mpr ((rational_table _).mpr h₀)).sub
  rintro _ ⟨k,rfl⟩
  exact ⟨k,(i,j),(coordinates c A i j k).symm⟩

theorem multiplication_run (h : Table (Height.Ticket.gauge (words c) (small c))
    (A.map (restore (generator c).b)) b) (i i' : ι) (j j' : α) (k : Fin (n+1)) :
    let v := load (A i j)
    let w := load (A i' j')
    let M := companion ℚ c
    let B := decoded n b
    let u := shiftCost (n+1) B
    Joint rational (Prefixes M v) u ∧
    Joint rational (PartialDots (act M v) w) (u+B+(n+1)) ∧
    WeightBits.Height (((timesCode (K:=ℚ) (n+1)).program.run (M,v,w)).1 k) (u+B+(n+1)) := by
  dsimp only
  obtain ⟨hp,_,hd,_,_⟩ := scalar_components c (loaded_joint c h i j) (loaded_joint c h i' j')
  rw [((timesCode (K:=ℚ) (n+1)).spec _).1]
  exact ⟨hp,hd,hd.reduced (contains_output _ _ _ ⟨k,rfl⟩)⟩

theorem inversion_run (h : Table (Height.Ticket.gauge (words c) (small c))
    (A.map (restore (generator c).b)) b) (i : ι) (j : α) (k : Fin (n+1))
    (R : Gauss.Rect ℚ (n+1) (n+1) t) :
    let v := load (A i j)
    let M := companion ℚ c
    let u := shiftCost (n+1) (decoded n b)
    let e := (n+1)*(u+(n+1))
    Joint rational (Prefixes M v) u ∧
    Table rational (act M v)⁻¹ e ∧
    Joint rational (PartialDots (act M v)⁻¹ (unit ℚ (n+1))) (e+(n+1)) ∧
    WeightBits.Height (((invertCode R).program.run (M,v)).1 k) (e+(n+1)) := by
  dsimp only
  obtain ⟨hp,_,_,hi,hd⟩ := scalar_components c (loaded_joint c h i j) (unit_height (n+1))
  rw [((invertCode R).spec _).1]
  exact ⟨hp,hi,hd,hd.reduced (contains_output _ _ _ ⟨k,rfl⟩)⟩

end WLMI.Uniform.Rational
