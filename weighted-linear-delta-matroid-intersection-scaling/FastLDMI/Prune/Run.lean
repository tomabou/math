import FastLDMI.Prune.Code
import FastLDMI.Pulse.Core

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Prune
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {H : Finset V} {C : V → Prop} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {g : V → K}

namespace Code
open Micro Micro.Code
variable [DecidableEq K]

def branches (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (1200*(v.len+1)) (fun z : Key V K => record z.1 z.2) := by
  let A := Key V K × (V → K)
  let x := input K (A × V)
  let mask := x.first.first.first.mem v x.last
  let w := x.first.first.last.node v x.last
  let y := input K ((A × V) × Payload V K)
  let n := (y.last.first.pair (y.first.first.last.pair y.last.last.last)).use .fork
  let t := w.inspect w (w.fst (Leaves V K)) n
  let s := tab v (mask.branch t w)
  let g := (input K (Key V K)).last.seq (keepRow v K)
  let c := g.bind s
  refine (c.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z; funext i
  simp only [record,id_eq,decide_eq_true_eq]
  cases z.2.nodes i <;> rfl

def bed (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (1400*(v.len+1)^2)
      (fun z : Key V K => (trim z.1 z.2).toBed) := by
  let t := input K (Key V K)
  let x := t.last
  let b := (x.roots.pair (x.contacts.pair (t.first.pair x.prices))).pair (axes v K)
  let y := b.seq ((tab v (tab v (Motion.Code.four v K))).use .matrix)
  let z := (x.roots.pair (x.prices.pair y)).use .makeBed
  exact z.cap (by simp only [Atom.time]; nlinarith)

def run (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (2800*(v.len+1)^2) (fun z : Key V K => trim z.1 z.2) :=
  (((bed v K).pair (branches v K)).use .makeStore).cap (by simp only [Atom.time]; nlinarith)

theorem execute (v : Axis V) (x : Store V K) (H : Finset V) :
    (Pulse.eval (run v K) (H,x)).val = trim H x ∧
    (Pulse.eval (run v K) (H,x)).time ≤ 1+2800*(v.len+1)^2 :=
  ⟨rfl,Pulse.eval_le _ _⟩
end Code


end
end FastLDMI.Prune
