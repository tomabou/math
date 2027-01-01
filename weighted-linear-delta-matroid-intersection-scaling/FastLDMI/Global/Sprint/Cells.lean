import FastLDMI.Global.Sprint.Advance

/-! # Two sparse congruences on an arbitrary complete matrix -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Micro Micro.Code

abbrev Pair (V K : Type) := Store V K × Matrix V V K
abbrev Job (V K : Type) := (V → V) × Pair V K × Finset V

def update (m : V → V) (x : Store V K) (p : Motion.Decision V K) (G : Matrix V V K) :=
  (undo (stage m x p 1)).transformed (p.transformed G)

theorem update_ok (w : Arbor.Change Q x X p 1) (Y : Matrix V V K) :
    update Q.mate x p (Table.inBasis X Y) = Table.inBasis (basisAfter Q.mate x p 1 X) Y := by
  rw [basisAfter,inBasis_mul,inBasis_mul]
  simp only [Table.inBasis,w.pending.undo_ok.inv,w.consistent.inv,update,
    FastLDMI.Motion.Decision.transformed]

def tick [DecidableEq K] (v : Axis V) (t : Job V K) : Pair V K :=
  let p := Arbor.Code.chosen v t.2.1.1 t.2.2
  (advance t.1 t.2.1.1 p 1,update t.1 t.2.1.1 p t.2.1.2)

variable [DecidableEq K]

def four (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (640*(v.len+1)^2)
      (fun x : FastLDMI.Motion.Code.Live V K => x.2.transformed x.1.2.1) :=
  ((tab v (tab v (FastLDMI.Motion.Code.four v K))).use .matrix).cap
    (by simp only [Micro.Atom.time]; nlinarith)

def tickCode (v : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (200000*(v.len+1)^2) (tick (K:=K) v) := by
  let A := Job V K
  let p := input K A
  let k := ((p.last.first.first.pair p.last.last).seq (Arbor.Code.pack V K)).seq
    (FastLDMI.Motion.Code.inspect v K)
  let B := A × Finset V × FastLDMI.Motion.Decision V K
  let j := input K B
  let m := j.first.first
  let x := j.first.last.first.first
  let G := j.first.last.first.last
  let t := j.first.last.last
  let q := j.last.last
  let C := m.pair (x.pair (q.pair (small K B 1 (by decide))))
  let S := C.seq (Arbor.Code.prepare v K)
  let F := ((x.roots.pair (G.pair (t.pair x.prices))).pair q).seq (four v K)
  let U := S.seq (Arbor.Code.unwind v K)
  let H := ((x.roots.pair (F.pair (t.pair x.prices))).pair U).seq (four v K)
  let b := (S.seq (Arbor.Code.reopen v K)).pair H
  exact (k.bind b).cap (by simp only [Micro.Atom.time]; nlinarith)

end
end FastLDMI.Global.Sprint
