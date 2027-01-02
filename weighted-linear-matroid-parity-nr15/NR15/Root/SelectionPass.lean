import NR15.Root.Selected

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag.M1
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Schur NR15.Run DNS DNS.Spine NR53.Front

variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype J] [DecidableEq J]
  {K : Matrix I I F} {h : I → I} {S T : Finset I}
  {f : I → F} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
  {L : List (Section I F)} {v : Seed F} {r : Mem F} {Y : Report F}

theorem Toned.lift {L : List (Section T F)}
    (a : Toned (here T χ) (here T p) L) : Toned χ p (L.map Section.lift) := by
  intro b m
  obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
  cases b with
  | second => trivial
  | first _ _ _ =>
    intro j z d
    obtain ⟨j,t₁,rfl⟩ := mem_image.mp z
    rw [extend,dite_eq_left j.property] at d
    exact a _ t _ t₁ d

theorem Toned.append {M : List (Section I F)}
    (a : Toned χ p L) (b : Toned χ p M) : Toned χ p (L++M) := by
  intro l m
  exact (List.mem_append.mp m).elim (a _) (b _)

def slide (v : Seed F) (s : Stack) : Seed F := (v.1,v.2.1,s)

theorem slid {l : Stack} (a : Spine.Stored K h e χ v)
    (s : Stars K h) (o : AllOrNone h T) (g : Stack.Lists l (T.image e)) :
    Stored (within T K) (owner o s.idem) (here T e) (here T χ) (slide v l) := by
  refine ⟨fun _ _ w => Subtype.ext (a.inj w),?_,fun i => a.color _,fun i j => a.input _ _,
    fun i => a.index _⟩
  rw [DNS.names,image_cast,cast_full]
  exact g

theorem Selected.lift {s : Stars K h} {o : AllOrNone h T}
    (a : Selected (within T K) (owner o s.idem) (here T e) (cut T f)
      (here T χ) (here T p) Y) :
    ∃ L U, Reached K h T f T L U ∧ Print e L Y.1 ∧ Stack.Lists Y.2 (U.image e) ∧
      Toned χ p L := by
  obtain ⟨L,U,x,y,z,q⟩ := a
  have u := x.lift s
  rw [cast_full] at u
  exact ⟨_,_,u,y.lift,by rw [← image_cast]; exact z,q.lift⟩

end NR15.Root.Flag.M1
