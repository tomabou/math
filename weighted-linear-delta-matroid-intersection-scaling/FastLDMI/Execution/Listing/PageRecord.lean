import FastLDMI.Execution.Listing.PageLoop

/-! # Projection and reconstruction preserve the order of the expansion operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Page
open Subcalls.Pages

variable {w : Subcalls.Pages A B C} {R D s p : ℕ} {y : B} {x : C}
  {l : Script (Arg A B)} {t : Tape}

theorem Walk.forward (h : Walk w R D y s p x l) :
    Pass w R D y s p x (project (read w) l) := by
  induction h with
  | done g u =>
    rw [project_append,attempt_eq,commit_eq]
    exact .done g u
  | more g u h ih =>
    rw [project_append,project_append,attempt_eq,repeatStep_eq]
    exact .more g u ih

theorem reconstruct (h : Pass w R D y s p x t) :
    ∃ l, Walk w R D y s p x l ∧ project (read w) l = t := by
  induction h with
  | @done y s p v q g u =>
    exact ⟨_,.done g u,by rw [project_append,attempt_eq,commit_eq]⟩
  | more g u h ih =>
    obtain ⟨k,a,e⟩ := ih
    exact ⟨_,.more g u a,by rw [project_append,project_append,attempt_eq,repeatStep_eq,e]⟩

def body (w : Subcalls.Pages A B C) (R D : ℕ) : Body (A × ℕ) C where
  Arg := Arg A B
  act := read w
  run a x l := ∃ k, Walk w R D (w.boot a).val.1 (width a.2).value (w.boot a).val.2 x k ∧
    l = initial a ++ k

theorem covers (w : Subcalls.Pages A B C) (R D : ℕ) :
    Covers (body w R D) (w.run R D) := by
  constructor
  · rintro a x l ⟨u,d,e⟩
    refine ⟨_,d.forward,?_⟩
    rw [e,project_append]
    exact congrArg (· ++ project (read w) u) (initial_eq w a)
  · rintro a x t ⟨k,d,e⟩
    obtain ⟨l,v,g⟩ := reconstruct d
    refine ⟨initial a ++ l,⟨l,v,rfl⟩,?_⟩
    change project (read w) (initial a ++ l) = t
    rw [project_append,initial_eq,g,e]
  · rintro a x z l k ⟨u,d,e⟩ ⟨v,g,f⟩
    obtain ⟨r,h⟩ := d.single g
    exact ⟨r,by rw [e,f,h]⟩

end Page

end
end FastLDMI.Listing
