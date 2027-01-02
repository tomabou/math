import NR15.Root.FieldCross

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

variable {D E : Finset T} {b : Section T F} {c : Section I F}
    {L : List (Section T F)} {n : ℕ}
variable (w : Yard K h T)
include w

theorem Yard.small (p : Small n (owner w.all w.idem) b) :
    Small n h b.lift := by
  cases b with
  | second => trivial
  | first =>
    rcases p with m|m
    · exact .inl (by rwa [Spine.cast_card])
    exact .inr (w.unit m)

theorem Yard.useful (p : Useful (within T (mask K h)) (owner w.all w.idem) D b) :
    Useful K h (castOut D) b.lift := by
  cases b with
  | second => trivial
  | first =>
    rcases p with ⟨i,m,j,q,d⟩|y
    · refine .inl ⟨i.val,(mem_out _).mpr m,j.val,(mem_out _).mpr q,?_⟩
      intro u
      apply d
      change mask K h i.val j.val = 0
      rw [mask,Matrix.of_apply,u,ite_self]
    exact .inr (w.unit y)

theorem Yard.parts (p : OrderedParts (within T (mask K h)) (owner w.all w.idem) n D L E) :
    OrderedParts K h n (castOut D) (L.map Section.lift) (castOut E) := by
  induction p with
  | nil => exact .nil _
  | @cons b X S L v y k z l t ih =>
    rw [List.map_cons]
    refine .cons (w.section_ v) (by rw [Section.lift_axes]; exact image_mono _ y)
      (w.small k) ?_ (later_off (w.section_ v) (disjoint_left.mpr (fun _ r s => (mem_sdiff.mp s).2 r)) ?_) ?_
    · rw [Section.lift_axes,← cast_sdiff]
      exact w.useful z
    · rw [Section.lift_axes,← cast_sdiff]
      exact Section.lift_later l
    rwa [Section.lift_axes,← cast_sdiff]

theorem Yard.reaches
    (p : Reached (within T (mask K h)) (owner w.all w.idem) univ (cut T f) D L E) :
    Reached K h T f (castOut D) (L.map Section.lift) (castOut E) := by
  induction p with
  | stop S z =>
    refine .stop _ ?_
    intro i m
    obtain ⟨w,q,rfl⟩ := mem_image.mp m
    exact z _ q
  | @head S U b L v m p l t ih =>
    rw [List.map_cons]
    refine .head (w.section_ v) (by rw [Section.lift_axes]; exact image_mono _ m) ?_
      (later_off (w.section_ v) (disjoint_left.mpr (fun _ r s => (mem_sdiff.mp s).2 r)) ?_) ?_
    · intro x z
      obtain ⟨y,u,rfl⟩ := Section.in_lift z
      apply w.same.symm.space
      simpa only [cast_full] using cast_space w.all w.idem (p u)
    · rw [Section.lift_axes,← cast_sdiff]
      exact Section.lift_later l
    rwa [Section.lift_axes,← cast_sdiff]

end NR15.Root.Fieldwork
