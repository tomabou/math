import FastLDMI.DTree.Packet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Direct row and column sweeps for the heavy child -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}


def blend (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) (u : Index (Part g j))
    (v : Part g j → K) (x : Tag g T) :=
  u.total fun i =>
    let y := Tag.entry a E F B x (.atom j i)
    ⟨v i*y.value,y.cost+steps [.read,.read,.write,.read,.read,.read,.read,
      .read,.read,.jump,.read,.read,.read,.mul,.write]⟩

omit [Fintype T] [DecidableEq T] in
theorem blend_ok (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) (u : Index (Part g j))
    (v : Part g j → K) (x : Tag g T) :
    (blend a E F B j u v x).value =
      Channel.pair a E F B (x.view K) (.arm j v) ∧
    (blend a E F B j u v x).cost ≤ 7+118*u.len := by
  unfold blend
  rw [Channel.linear]
  obtain ⟨p,b⟩ := u.total_spec (n:=107) (fun i =>
    let y := Tag.entry a E F B x (.atom j i)
    ⟨v i*y.value,y.cost+15⟩) (fun _ => le_rfl)
  refine ⟨p.trans ?_,b⟩
  exact sum_congr rfl (fun i _ => congrArg (v i*·) (Tag.entry_val a E F B x (.atom j i)))

def testRow (w : Index (Axes T I)) (a z : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) (y : Axes T I → K) (i : Part g j) :=
  w.total fun k =>
    let t := Tag.entry a E F B (.atom j i) (Tag.point z k)
    ⟨t.value*y k,t.cost+steps [.read,.read,.write,.read,.jump,.read,.jump,.read,.read,
      .write,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.mul,.write]⟩

theorem testRow_ok (w : Index (Axes T I)) (a z : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (j : I) (y : Axes T I → K) (i : Part g j) :
    (testRow w a z E F B j y i).value = question a (atoms K z) E F B j y i ∧
    (testRow w a z E F B j y i).cost ≤ 7+125*w.len := by
  obtain ⟨p,b⟩ := w.total_spec (n:=114) (fun k =>
    let t := Tag.entry a E F B (.atom j i) (Tag.point z k)
    ⟨t.value*y k,t.cost+22⟩) (fun _ => le_rfl)
  refine ⟨p.trans ?_,b⟩
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Tag.entry_val,Tag.point_view]
  rfl

def inspect (w : Index (Axes T I)) (a z : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (j : I) (u : Index (Part g j))
    (y : Axes T I → K) :=
  u.fill 0 fun i =>
    let t := testRow w a z E F B j y i
    ⟨t.value,t.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.write]⟩

theorem inspect_ok (w : Index (Axes T I)) (a z : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (j : I) (u : Index (Part g j))
    (y : Axes T I → K) :
    (inspect w a z E F B j u y).value = question a (atoms K z) E F B j y ∧
    (inspect w a z E F B j u y).cost ≤ 8+(26+125*w.len)*u.len := by
  unfold inspect
  rw [show 26+125*w.len = 7+(19+125*w.len) by omega]
  apply Index.fill_spec
  · exact fun i => (testRow_ok w a z E F B j y i).1
  intro i
  have x := (testRow_ok w a z E F B j y i).2
  simp only [steps,List.length_cons,List.length_nil]
  omega

end Online

end
end FastLDMI.DTree
