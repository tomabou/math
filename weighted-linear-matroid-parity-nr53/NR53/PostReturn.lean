import NR53.PostData

/-! Read back the recorded pivots in the very same format used for the original forest. This permits subsequent calls. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}

variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable {q : I → ℤ} {L : Set I} {l : ℤ} {a : I} {v : I → F}

namespace Job

def newFlags (x : Job F) : Mem Replace.Directive :=
  tab (0,(fun _ => 0),0,0,fun _ => false) x.count (fun o =>
    ((x.solve.1.1 o).1,(fun _ => 0),(x.actions o).2.1,(x.actions o).2.2,(x.actions o).1))

def newCols (x : Job F) := rectangle x.count x.width (fun o i =>
  Replace.unit F (x.solve.1.1 o).1 i - (x.solve.1.1 o).2 i)

def refreshed (x : Job F) : Replace.Packet F := (x.count,(x.width,x.newFlags),x.newCols)

def next (x : Job F) (e : I ≃ Fin x.width) : Archive F I := ⟨x.refreshed,e⟩

def output (x : Job F) := (x.refreshed,x.solve.2.1,x.solve.1)

omit [Fintype I] in
theorem written (b : WrittenAt (x.session e) o L π p s l a v A₀) :
    (x.next e).Known o L π p s l a v A₀ := by
  have d : o < x.count := b.valid
  have f : (x.next e).flags o =
      ((x.solve.1.1 o).1,(fun _ => 0),(x.actions o).2.1,(x.actions o).2.2,(x.actions o).1) :=
    by change x.newFlags o = _;rw [newFlags,tab_in _ _ d]
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Archive.zone,f]
    exact b.zone _
  · rw [f]
    exact b.time
  · rw [f]
    exact b.goal
  · rw [f]
    exact b.chose
  · rw [← b.record]
    funext i
    change rectangle x.count x.width x.newCols o (e i).val =
      axis F i a - (x.solve.1.1 o).2 (e i).val
    have h : (x.solve.1.1 o).1 = (e a).val := b.chose
    rw [rectangle_in _ d (e i).isLt,newCols,rectangle_in _ d (e i).isLt,
      h,Replace.unit_at F e a i]

theorem again (u : Kept (WrittenAt (x.session e)) r o α π p s P₀ A₀) :
    Kept (x.next e).Known r o α π p s P₀ A₀ := by
  induction u with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d a b => exact .merge a b d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (written k)
  | adjust _ a b c => exact .adjust c a b

omit [Fintype I] [DecidableEq I] in
theorem final_charge (x : Job F) (e : I ≃ Fin x.width) (i : I) :
    x.output.2.1 (e i).val = (x.session e).charge x.count i :=
  congrArg (fun y => y.1 (e i).val) x.success.2

end Job

end NR53.Postorder
