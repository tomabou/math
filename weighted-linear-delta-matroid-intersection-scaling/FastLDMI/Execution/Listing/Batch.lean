import FastLDMI.Execution.Listing.Retry

/-! # Equivalence of complete sequences of trials on their actual arguments -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Demand
open Subcalls.Trial

theorem Batch.single {w : Session A U V X} {d : Data (Fin n) I} {x y z : A}
    {q : Cap} {l k : Script (Arg A U V X)} (a : Batch w d x q y l) (b : Batch w d x q z k) :
    y = z ∧ l = k := by
  induction a generalizing z k with
  | done go stop =>
    cases b with
    | done e u =>
      obtain ⟨g,rfl⟩ := go.single e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨rfl,rfl⟩
    | more e u =>
      obtain ⟨g,_⟩ := go.single e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [stop] at u
  | more go yes change tail ih =>
    cases b with
    | done e u =>
      obtain ⟨g,_⟩ := go.single e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [yes] at u
    | more e u shift t =>
      obtain ⟨g,rfl⟩ := go.single e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      obtain rfl := cap_ext (change.symm.trans shift)
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩


variable {w : Subcalls.Session A U V X} {d : Data (Fin n) I} {q : Cap}
  {x y : A} {l : Script (Arg A U V X)} {t : Tape}

theorem Batch.forward (a : Batch w d x q y l) : Loop w d x q y (project (read w) l) := by
  induction a with
  | done g u =>
    rw [one_eq]
    exact .done g.forward u
  | more g u h _ ih =>
    rw [project_append,project_append,one_eq,failOps_eq]
    exact .more g.forward u h ih

theorem reconstruct (a : Loop w d x q y t) :
    ∃ l, Batch w d x q y l ∧ project (read w) l = t := by
  induction a with
  | done g u =>
    obtain ⟨l,h,f⟩ := restore g
    exact ⟨_,.done h u,by rw [one_eq,f]⟩
  | more g u h _ ih =>
    obtain ⟨l,a,f⟩ := restore g
    obtain ⟨k,v,e⟩ := ih
    exact ⟨_,.more a u h v,by rw [project_append,project_append,one_eq,failOps_eq,f,e]⟩

end Demand

end
end FastLDMI.Listing
