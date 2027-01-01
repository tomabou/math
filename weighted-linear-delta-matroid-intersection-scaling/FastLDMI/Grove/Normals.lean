import FastLDMI.Grove.Revise
import FastLDMI.Prune.Run
import FastLDMI.Maintain.Code.Prepare

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def normals (v : Axis V) (x : Store V K) (d : Decision V K) :=
  tab v fun i => do
    let y ← read d.row i
    let h ← read x.m i
    let s ← equal v h i
    let e ← test s (fun _ => ref (1:K)) (fun _ => ref 0)
    let r ← fsub y e
    let k ← join x i
    let z ← Pulse.eval (Prune.Code.prior v K) k
    fadd r z

theorem normals_val (v : Axis V) (x : Store V K) (d : Decision V K) :
    (normals v x d).val = Grove.row x d := by
  funext i
  simp only [normals,tab_val,bind_val,test_val,ref_val,equal,Pulse.read,decide_eq_true_eq,
    fsub,fadd,Pulse.join,Pulse.eval,Grove.row]

theorem normals_le (v : Axis V) (x : Store V K) (d : Decision V K) :
    (normals v x d).time ≤ 4+v.len*300 := by
  apply tab_le (n:=296)
  intro i
  exact (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => block (Grove.Code.branch _ (n:=1) le_rfl le_rfl) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 4) fun _ =>
    block (eval_le ..) fun _ => le_refl 3).trans (by decide)

def growNode (R : Matrix V V K) (g : V → K) (u : ℤ) (t : Twig V K) :=
  inspectTwig t (fun _ => ref Twig.point)
    (fun _ J => do
      let a ← ref R
      let b ← ref J
      ref (Twig.pair a b))
    (fun l _ y z => do
      let p ← intAdd l u
      makeFork p g y z)

theorem growNode_val (R : Matrix V V K) (g : V → K) (u : ℤ) (t : Twig V K) :
    (growNode R g u t).val = prolong R g u t := by cases t <;> rfl

theorem growNode_le (R : Matrix V V K) (g : V → K) (u : ℤ) (t : Twig V K) :
    (growNode R g u t).time ≤ 29 := by
  cases t
  · exact (show 14 ≤ 29 by decide)
  · exact (show 21 ≤ 29 by decide)
  · exact (le_refl 29)


end
end FastLDMI.Grove.Code
