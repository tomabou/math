import FastLDMI.Hunt.Init
import FastLDMI.Motion.Plan

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

open Motion
def label (o : V → V → Pulse K) (f : V → K) (s : State V K) (i : V) := do
  let k ← mode s i
  let a ← sameKind K k .full
  test a (fun _ => ratio o f s i) (fun _ => ref 0)

def finish (d : Axis V) (o : V → V → Pulse K) (f : V → K) (s : State V K) := do
  let t ← ref s.tag
  let b ← tab d (mode s)
  let x ← tab d (label o f s)
  ref (Decision.mk t b x)

def decision (D : Data V K) (s : State V K) := Decision.mk s.tag s.mode (s.label D)

def Solved (M : Model D) (C : Finset V) (q : V → ℤ) (c : ℤ) (a : Decision V K) :=
  ∃ s, Sound M C q c s ∧ s.Finished D ∧ a = decision D s

def solve (d : Axis V) (m : V → V) (o : V → V → Pulse K) (f : V → K)
    (h : V) (p b : List V) := do
  let t ← scan d m o f h p b
  finish d o f t

namespace Reads
variable (g : Reads D o)
include g

theorem label_val (s : State V K) (i : V) : (label o D.c s i).val = s.label D i := by
  simp only [label,bind_val,test_val,mode_val,g.ratio_val,ref_val,State.label]
  split
  · rename_i e; rw [if_pos ((sameKind_val ..).mp e)]
  · rename_i e; rw [if_neg (mt (sameKind_val ..).mpr e)]

theorem label_le (s : State V K) (i : V) : (label o D.c s i).time ≤ 1140 := by
  simp only [label,bind_time,test_time,mode_time,mode_val,ref_time]
  have := sameKind_le (K:=K) (s.mode i) .full
  have := g.ratio_le D.c s i
  split <;> omega

theorem finish_val (d : Axis V) (s : State V K) :
    (finish d o D.c s).val = decision D s := by
  simp only [finish,bind_val,tab_val,mode_val,g.label_val,ref_val,decision]

theorem finish_le (d : Axis V) (s : State V K) :
    (finish d o D.c s).time ≤ 1200*(d.len+1) := by
  unfold finish
  refine (local_block fun _ => block (tab_le d fun i => (mode_time s i).le) fun _ =>
    block (tab_le d (g.label_le s)) fun _ => le_refl 1).trans ?_
  omega

theorem finish_ok (d : Axis V) (z : Done M C q c t) :
    (finish d o D.c t).Ensures (Solved M C q c) (1200*(d.len+1)) := by
  obtain ⟨s,y,w,e⟩ := z
  refine ⟨⟨s,y,e,?_⟩,g.finish_le _ _⟩
  rw [g.finish_val]
  have v : s.label D = t.label D := by
    funext i; simp only [State.label,w.mode,w.ratio y.valid]
  rw [decision,decision,w.tag,w.mode,v]
end Reads

variable {p b : List V}
theorem Setup.solve (u : Setup D o C h p b q c) (d : Axis V) (m : M.Facts) :
    (Code.solve d D.hub o D.c h p b).Ensures (Solved M C q c)
      (1400*(d.len+1)+32768*(C.card+1)*((small D C h).card+1)) := by
  unfold Code.solve
  exact ((u.scan d m).then_do (fun _ e => u.reader.finish_ok d e)).mono (by omega)


end
end FastLDMI.Hunt.Code
