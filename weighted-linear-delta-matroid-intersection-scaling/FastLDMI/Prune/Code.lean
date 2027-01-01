import FastLDMI.Prune.Forest
import FastLDMI.Micro.Forest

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
abbrev Key (V K : Type) := Finset V × Store V K

def prior (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 256 (fun z : Store V K × V => old z.1 z.2) := by
  let t := input K (Store V K × V)
  let w := t.first.twig v t.last
  let y := input K ((Store V K × V) × Payload V K)
  let k := y.last.last.first.atIdx v y.first.last
  let p := w.inspect (zero K _) (zero K _) k
  refine (p.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  simp only [old,id_eq]
  cases x.1.nodes (x.1.m x.2) <;> rfl

def keepRow (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(v.len+1)) (fun z : Store V K => row z) := by
  let x := input K (Store V K × V)
  let i := x.last
  let j := x.first.root v i
  let f := x.first.prices
  let p := (f.atIdx v i).le (f.atIdx v j)
  let g := tab v (p.branch (prior v K) (zero K _))
  refine (g.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z; funext i; simp [row]

def change (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 512 (fun z : Key V K × V => entry z.1.1 z.1.2 z.2) := by
  let t := input K (Key V K × V)
  let s := t.first.last
  let h := s.root v t.last
  let r := t.first.first.mem v h
  let q := input K ((Key V K × V) × Payload V K)
  let f := q.last.last.first.atIdx v q.first.last
  let g := (s.prices.atIdx v h).lt (s.prices.atIdx v t.last)
  let u := (g.fst (Payload V K)).branch (f.use .neg) (zero K _)
  let k := ((h.index v t.last).fst (Payload V K)).branch (one K _) u
  let w := (s.twig v t.last).inspect (zero K _) (zero K _) k
  let a := r.branch w (zero K _)
  refine (a.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z
  simp only [entry,id_eq,decide_eq_true_eq]
  cases z.1.2.nodes (z.1.2.m z.2) <;> rfl

def axes (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (640*(v.len+1)) (fun z : Key V K => shear z.1 z.2) := by
  let x := right K (Finset V) (Store V K)
  let p := tab v (Micro.Code.atom (K:=K) (.kind (A:=Key V K × V) .off))
  let r := (x.roots.pair (p.pair (tab v (change v K)))).use .makePlan
  exact r.cap (by simp only [Atom.time]; omega)
end Code


end
end FastLDMI.Prune
