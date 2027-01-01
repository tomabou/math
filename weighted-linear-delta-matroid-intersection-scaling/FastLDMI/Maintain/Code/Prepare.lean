import FastLDMI.Maintain.Code.Merge

/-! # Computing the temporary forest by explicit indexed operations -/
open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor.Code
open Polar Motion Micro Micro.Code
noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] [Fintype V]

def renumber (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (128*(d.len+1)) (fun x : Job V K => rename x.2.1 x.2.2.1) := by
  let a := input K (Job V K × V)
  let x := a.first.last.first
  let p := a.first.last.last.first
  let i := a.last
  let m := ((p.mode d i).use (.isKind .full)).branch (p.group d i) (x.root d i)
  let y := tab d m
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro t; funext j
  simp [rename]

def blank (d : Axis V) (K A : Type) [Field K] [DecidableEq K] :
    Micro.Code K (8*(d.len+1)) (fun _ : A => (∅ : Finset V)) := by
  let y := mask d (Micro.Code.atom (K := K) (.flag (A := A × V) false))
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x; simp

def snapshot (x : Store V K) (t : Finset V) : Motion.Code.Block V K :=
  (x.m,x.B,t,x.q)

def pack (V K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 64 (fun x : Store V K × Finset V => snapshot x.1 x.2) := by
  let s := left K (Store V K) (Finset V)
  let t := right K (Store V K) (Finset V)
  exact (s.roots.pair (s.contacts.pair (t.pair s.prices))).cap (by simp only [Atom.time]; omega)

def charged (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (128*(d.len+1)) (fun x : Store V K × Decision V K => (snapshot x.1 ∅,x.2)) := by
  let A := Store V K × Decision V K
  let a := input K A
  let y := ((a.first.pair (blank d K A)).seq (pack V K)).pair a.last
  exact y.cap (by simp only [Atom.time]; omega)

def prepare (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (6000*(d.len+1)^2) (fun a : Job V K =>
      stage a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let z := (input K (Job V K)).last
  let h := (z.first.pair z.last.first).seq (charged d K)
  let B := h.seq (Motion.Code.updateB d K)
  let q := (h.pair z.last.last).seq (Motion.Code.updateQ d K)
  let t := ((renumber d K).pair (q.pair B)).use .makeBed
  let y := (t.pair (records d K)).use .makeStore
  exact y.cap (by simp only [Atom.time]; nlinarith)

end
end FastLDMI.Arbor.Code
