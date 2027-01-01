import FastLDMI.Audit.Sites.Stage
import FastLDMI.Audit.Sites.Sources

/-!
The list of flat entries is installed once and kept for later evaluation
and recovery. The designation array is produced while writing the
source table. Both handles are part of the state passed to the next
instruction, with no conversion of the forest at that boundary.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable {N : List (Bundle V K)}

structure PanelData (V K : Type) (l : List V) (n : ℕ) where
  entries : List (TF.Entry V K)
  source : TJ.Queue.Start l → V
  tab : BuildMany.Panel V K n

def panelRows (B : Matrix V V K) (s D : Finset V) (u : V → V)
    (x : V) (l : List V) (C : V → V → K) (N : List (Bundle V K)) (n : ℕ) :
    Measured (PanelData V K (x::l) n) :=
  let t := stage N
  let p := setupRows n B ⟨s,x,0⟩ t.result.1
  let a := openRows s D u N n
  let b := zeros K n
  let z := gatherRows n t.result.1 C (x::l)
  let src := fun i => (z.result.2 i).getD b.result
  ⟨⟨t.result.1,fun i => z.result.1 (OrderDual.ofDual i),
     ⟨fun j => (src j,p.result.1.2),p.result.1.2,p.result.2,a.result⟩⟩,
    t.time+p.time+a.time+z.time+b.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

theorem panel_exact (e : Ordered d N) (B : Matrix V V K) (s D : Finset V) (u : V → V)
    (x : V) (l : List V) (C : V → V → K) (n : ℕ) :
    let p := BuildMany.panel d B s D u x l C (blocks N) n
    panelRows B s D u x l C N n =
      ⟨⟨Loom.flat (blocks N),TJ.Queue.designation (x::l),p.result⟩,p.time⟩ := by
  simp only [panelRows,stage_exact,setup_exact,open_exact _ _ _ _ e,zeros_exact,
    gather_exact,BuildMany.panel]
  have a (i : V) : (if i ∈ x::l then some (TF.fill n (Loom.flat (blocks N)) (C i)).result
      else none).getD 0 = (if i ∈ x::l then (TF.fill n (Loom.flat (blocks N)) (C i)).result
      else 0) := by split <;> rfl
  simp only [a]
  rfl

end

end FastLDMI.Audit.Sites
