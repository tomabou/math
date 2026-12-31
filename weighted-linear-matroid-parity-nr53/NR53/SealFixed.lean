import NR53.OpenForm
import NR53.RootSets

/-! A fixed singleton can be carried through any split with zero internal row and fixed image. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Finset Matrix Module Skew
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B : Form F (I → F)} {a : I → H} {Z : Finset I} {x y : Ext F (I → F)}

namespace SplitForm
variable (q : SplitForm a A B)

def Stable (q : SplitForm a A B) (Z : Finset I) : Prop :=
  ∀ i ∈ Z, q.lift (axis F i) = axis F i ∧
    ∀ j, q.localForm.val (axis F i) (axis F j) = 0

theorem through (m : OnAxes Set.univ x) :
    vac (B.C (q.send x)) = vac (A.C x) := by
  have e : (q.localForm.plus (B.pull q.lift)).C x = A.C x :=
    m.form_eq (fun i _ j _ => q.total i j)
  rw [send,Form.natural,← Form.combine,e,vac_push]

theorem preserve (v : q.Stable Z) (m : OnAxes Set.univ x)
    (l : List I) (e : ∀ i ∈ l, i ∈ Z) :
    OnAxes Set.univ (word F (axis F) l * x) ∧
    q.send (word F (axis F) l * x) = word F (axis F) l * q.send x := by
  induction l with
  | nil => rw [word,one_mul,one_mul];exact ⟨m,rfl⟩
  | cons i l ih =>
    obtain ⟨u,t⟩ := ih (fun j h => e j (by simp [h]))
    obtain ⟨r,d⟩ := v _ (e i (by simp))
    have f : Wedge.cut (q.localForm.val (axis F i))
        (q.localForm.C (word F (axis F) l * x)) = 0 := by
      rw [(u.contract _).cut_eq (g:=0),map_zero,LinearMap.zero_apply]
      intro j _;rw [d];rfl
    rw [word,mul_assoc,mul_assoc]
    refine ⟨.left (Set.mem_univ i) u,?_⟩
    unfold send at t ⊢
    rw [Form.expand,f,add_zero,map_mul,push_gen,r,t]

theorem vacuum (v : q.Stable Z) (m : OnAxes Set.univ x) :
    vac (B.C (fixedAxes F Z * q.send x)) = vac (A.C (fixedAxes F Z * x)) := by
  have t := q.preserve v m Z.toList (fun _ => mem_toList.mp)
  rw [fixedAxes,← t.2,q.through t.1]

end SplitForm

end NR53.Wedge
