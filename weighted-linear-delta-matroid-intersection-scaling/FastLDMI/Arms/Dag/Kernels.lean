import FastLDMI.Arms.Dag.Peak

/-! # Dense scalar loops used by the comparison controller -/
open Finset LDMI
namespace FastLDMI.Arms.Dag
open Micro

namespace Kernel

variable {I : Type} [Fintype I] [LinearOrder I] (K : Type) [Field K] [DecidableEq K]
    (d : Axis I)

abbrev width (d : Axis I) := 300 * (d.len+1)

def unite : Code K (width d) (fun x : Finset I × Finset I => x.1 ∪ x.2) := by
  let q := Code.input K ((Finset I × Finset I) × I)
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.mem d q.last).disj (q.first.last.mem d q.last))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp

def minus : Code K (width d) (fun x : Finset I × Finset I => x.1 \ x.2) := by
  let q := Code.input K ((Finset I × Finset I) × I)
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.mem d q.last).conj (q.first.last.mem d q.last).negate)) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp

def remove : Code K (width d) (fun x : Finset I × I => x.1.erase x.2) := by
  let q := Code.input K ((Finset I × I) × I)
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.mem d q.last).conj (q.last.index d q.first.last).negate)) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp [and_comm]

def includeOne : Code K (width d) (fun x : Finset I × I => insert x.2 x.1) := by
  let q := Code.input K ((Finset I × I) × I)
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.mem d q.last).disj (q.last.index d q.first.last))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp [or_comm]

def group : Code K (width d) (fun x : Finset I × (I → I) × I =>
    color x.1 x.2.1 x.2.2) := by
  let q := Code.input K ((Finset I × (I → I) × I) × I)
  let u := q.first.last
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.mem d q.last).conj ((u.first.atIdx d q.last).index d u.last))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp

def merge : Code K (width d) (fun x : (I → I) × Finset I × I =>
    repaint x.1 x.2.1 x.2.2) := by
  let q := Code.input K (((I → I) × Finset I × I) × I)
  let u := q.first.last
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch
    (u.first.mem d q.last) u.last (q.first.first.atIdx d q.last))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;funext i;simp [repaint]

def block : Code K (width d) (fun x : (I → K) × Finset I =>
    fun i => if i ∈ x.2 then 0 else x.1 i) := by
  let q := Code.input K (((I → K) × Finset I) × I)
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch
    (q.first.last.mem d q.last) (.atom .zero) (q.first.first.atIdx d q.last))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;funext i;simp

def axpy : Code K (width d) (fun x : (I → K) × K × (I → K) =>
    (1 : K) • x.1 + x.2.1 • x.2.2) := by
  let q := Code.input K (((I → K) × K × (I → K)) × I)
  let u := q.first.last
  refine Code.asFunction (Code.cap (Code.tab d ((q.first.first.atIdx d q.last).add
    (u.first.mul (u.last.atIdx d q.last)))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;funext i;simp

end Kernel
end FastLDMI.Arms.Dag
