import NR15.Root.HallRestart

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

theorem Same.space (w : Same K h B k T) (m : x ∈ Space K h T f) :
    x ∈ Space B k T f := fun g p => m _ fun _ u t => p _ (w.live u) (w.hit u t)

theorem mask_far (a : AllOrNone h T) (s : i ∉ T) (p : j ∈ T) :
    mask K h i j = K i j := ite_eq_right (fun u => s (a _ p _ u))

theorem later_off (p : c.Cert K h) (d : Disjoint c.axes S)
    (l : Later (mask K h) c.W S) : Later K c.W S := by
  intro x m i n
  rw [dotProduct_comm]
  have z := Hall.line_on p (x:=x) ⟨x,m,1,(one_smul _ _).symm⟩
  rw [dot_on (a:=K i) (b:=mask K h i) z (fun _ q =>
    (mask_far p.closed (disjoint_right.mp d n) q).symm),dotProduct_comm,l _ m _ n]

variable (w : Yard K h T)
include w

theorem Yard.unit {r : T} (p : UnitStar (owner w.all w.idem) r D) :
    UnitStar h r.val (castOut D) := by
  have b : h r.val = r.val := congrArg Subtype.val p.1
  refine ⟨b,fun j => ?_⟩
  constructor
  · intro t
    obtain ⟨v,u,rfl⟩ := mem_image.mp t
    exact congrArg Subtype.val ((p.2 v).mp u)
  intro t
  let y : T := ⟨j,w.all _ r.property _ (t.trans b.symm)⟩
  exact (mem_out y).mpr ((p.2 _).mpr (Subtype.ext t))

theorem Yard.section_ (p : b.Cert (within T (mask K h)) (owner w.all w.idem)) :
    b.lift.Cert K h := by
  cases b with
  | first D i c =>
    refine ⟨cast_all p.1,?_,?_⟩
    · rw [← Section.extend_axis]
      exact cast_end (by rw [cut_extend]; exact p.2.1)
    exact (w.same.symm.localize (sub_out _)).fill
      (cast_filled (o:=w.all) (a₀:=w.idem) (by rw [cut_extend]; exact p.2.2))
  | second => exact w.unit p

end NR15.Root.Fieldwork
