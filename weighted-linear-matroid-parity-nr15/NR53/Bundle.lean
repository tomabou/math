import NR53.ProjectionCode
import NR53.Iteration
import NR53.EnumLabels

/-! Concrete data for P.1.2. Arrays need only agree on active indices.
The original matrix, weights, selected IDs and the proof of the bound
are not passed to the compression program. -/
set_option autoImplicit false
namespace NR53
open Matrix Finset CrossInverse Phase Elim
abbrev Bundle (F : Type) := (ℕ × ℕ × ℕ) × Grid F × TreeData

namespace Bundle
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)
def r := x.1.1
def p := x.1.2.1
def h := x.1.2.2
abbrev m := x.r+x.h+x.h
abbrev t := 2*(x.p+x.h)
def a : Mat F x.m (x.p+x.h) := asMat _ _ x.2.1
def d := readTree x.m x.2.2

def mandatory : Grid F :=
  rectangle x.m x.m (fun i j =>
    if j < x.r+x.h then 0 else x.2.1 i (2*(x.p+(j-(x.r+x.h)))))

def equalities := faceTable x.m x.mandatory x.2.2.2.1
def pseudo := crossInverse x.m x.equalities
def inverse := block x.m x.m x.pseudo

def survives (E B : Grid F) (i : ℕ) :=
  decide (E i i = 0) && decide (B i i = 0)

def stay :=
  survives (mm x.m x.equalities x.pseudo) (mm x.m x.pseudo x.equalities)

def headIds := enumerate x.stay (x.r+x.h)
def tailIds := enumerate (fun j => x.stay (x.r+x.h+j)) x.h

omit [DecidableEq F] in
theorem mandatory_spec : block x.m x.m x.mandatory = Neat.required x.a := by
  rw [mandatory,block_rect]
  ext i j
  change Fin (x.r+x.h+x.h) at j
  induction j using Fin.addCases with
  | left j =>
    simp [block,Neat.required,j.isLt]
  | right j =>
    rw [Neat.required_last x.a i j]
    simp [block,a,asMat,leg]

omit [DecidableEq F] in
theorem face_spec : block x.m x.m x.equalities = x.d.face (Neat.required x.a) := by
  rw [equalities,Phase.face_spec,mandatory_spec]; rfl

theorem pseudo_spec : CrossInverse (x.d.face (Neat.required x.a)) x.inverse := by
  rw [← face_spec]; exact cross_spec _ _

theorem stay_iff (i : Fin x.m) : i ∈ retained x.inverse ↔ x.stay i.val := by
  have col := x.pseudo_spec.diag (i := i)
  have row := x.pseudo_spec.transpose.diag (i := i)
  rw [← Matrix.transpose_mul,Matrix.transpose_apply] at row
  have u : (x.inverse * x.d.face (Neat.required x.a)) i i =
      mm x.m x.pseudo x.equalities i.val i.val := by
    rw [inverse,← x.face_spec,← block_mm]; rfl
  have v : (x.d.face (Neat.required x.a) * x.inverse) i i =
      mm x.m x.equalities x.pseudo i.val i.val := by
    rw [inverse,← x.face_spec,← block_mm]; rfl
  simp only [retained,omitted,mem_sdiff,mem_univ,true_and,mem_union,col,row,u,v,stay,
    survives,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem labels (neat : Neat x.a) (loc : x.d.located (Neat.required x.a)) :
    ∃ (f : Fin (x.r+x.tailIds.1) → Fin (x.r+x.h)) (g : Fin x.tailIds.1 → Fin x.h),
      Sweep x.a x.d x.inverse f g ∧
      (∀ i, (f i).val = x.headIds.2 i.val) ∧ (∀ j, (g j).val = x.tailIds.2 j.val) := by
  have tail (j : Fin x.h) :
      j ∈ Extra.back (x.r+x.h) x.h (retained x.inverse) ↔ x.stay (x.r+x.h+j.val) :=
    (Extra.back_iff _ _).trans (x.stay_iff _)
  have front (i : Fin (x.r+x.h)) :
      i ∈ Extra.front (x.r+x.h) x.h (retained x.inverse) ↔ x.stay i.val :=
    (Extra.front_iff _ _).trans (x.stay_iff _)
  obtain ⟨g,hg,b⟩ := (enumerate_spec (fun j => x.stay (x.r+x.h+j)) x.h).labels tail
  have e := (x.pseudo_spec.sizes loc neat.bipartite).2
  rw [hg.card] at e
  obtain ⟨_,f,hf,a⟩ := (enumerate_spec _ _).named front e
  exact ⟨f,g,⟨neat,loc,x.pseudo_spec,hf,hg⟩,a,b⟩
end Bundle
end NR53
