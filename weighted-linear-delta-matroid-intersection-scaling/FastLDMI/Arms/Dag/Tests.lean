import FastLDMI.Arms.Dag.Kernels

/-! # Scalar guard programs and the mathematical relations they decide -/
open Finset LDMI
namespace FastLDMI.Arms.Dag
open Micro

variable {I : Type} [Fintype I] [LinearOrder I] (K : Type) [Field K] [DecidableEq K]

namespace Kernel

def active (d : Axis I) : Code K (width d)
    (fun x : Finset I × K × (I → K) => decide (x.2.1 ≠ 0 ∨ ∃ i ∈ x.1, x.2.2 i ≠ 0)) := by
  let q := Code.input K (Finset I × K × (I → K))
  let i := Code.right K (Finset I × K × (I → K)) I
  let a := q.fst I
  let marked := (a.first.mem d i).conj (a.last.last.atIdx d i).nz
  refine Code.asFunction (Code.cap (q.last.first.nz.disj (Emit.any d marked)) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;apply Bool.eq_iff_iff.mpr;simp

abbrev Seek (I K : Type) := Finset I × (I → K) × (I → K)

def mark (x : Seek I K) := x.1.filter (fun i => x.2.1 i ≠ 0 ∨ x.2.2 i ≠ 0)

def markCode (d : Axis I) : Code K (width d) (mark K (I := I)) := by
  let q := Code.input K (Seek I K × I)
  let i := q.last
  let a := q.first.last
  refine Code.asFunction (Code.cap (Code.mask d ((q.first.first.mem d i).conj
    ((a.first.atIdx d i).nz.disj (a.last.atIdx d i).nz))) ?_) ?_
  · simp only [Atom.time,width];ring_nf;omega
  intro x;ext;simp [mark]

def seek (d : Axis I) :
    Code K (600*(d.len+1)) (fun x : (I → ℕ) × Seek I K =>
      d.indices.foldl (fun y i => Order.pick (x.1,mark K x.2) i y) none) := by
  refine Code.cap (((Code.left K (I → ℕ) (Seek I K)).pair
    ((markCode K d).snd (I → ℕ))).seq (Order.peakCode K d)) ?_
  simp only [width];omega

end Kernel

namespace Order
variable {K} (d : Order I) (s : Finset I) (x y : Col I K) (i : I)

def last := d.peak (Kernel.mark K (s,x.r,y.r))

omit [Fintype I] in
theorem none : d.last s x y = none ↔ Quiet s x y := by
  have q := d.peak_max (Kernel.mark K (s,x.r,y.r))
  change Maximal _ (d.last s x y) at q
  constructor
  · intro e;rw [e] at q
    change Kernel.mark K (s,x.r,y.r) = ∅ at q
    intro j m
    have v : j ∉ Kernel.mark K (s,x.r,y.r) := by simp [q]
    simpa [Kernel.mark,m] using v
  intro e
  cases l : d.last s x y with
  | none => rfl
  | some i =>
    rw [l] at q
    obtain ⟨m,n⟩ := mem_filter.mp q.1
    exact (n.elim (fun u => u (e _ m).1) (fun u => u (e _ m).2)).elim

omit [Fintype I] in
theorem some : d.last s x y = some i ↔ Last s x y i := by
  have q := d.peak_max (Kernel.mark K (s,x.r,y.r))
  change Maximal _ (d.last s x y) at q
  constructor
  · intro e;rw [e] at q
    obtain ⟨m,n⟩ := mem_filter.mp q.1
    exact ⟨m,n,fun j u v => q.2 j (mem_filter.mpr ⟨u,v⟩)⟩
  intro e
  cases l : d.last s x y with
  | none =>
    have z := (d.none _ _ _).mp l _ e.1
    exact (e.2.1.elim (fun u => u z.1) (fun u => u z.2)).elim
  | some j =>
    rw [l] at q
    obtain ⟨m,n⟩ := mem_filter.mp q.1
    exact congrArg _ (le_antisymm (e.2.2 _ m n) (q.2 i (mem_filter.mpr ⟨e.1,e.2.1⟩)))

omit [Fintype I] in
theorem high : d.last s x x = Option.some i ↔ High s x i := by
  rw [d.some];simp [Last,High]

omit [Fintype I] in
theorem quiet : d.last s x x = Option.none ↔ ∀ i ∈ s, x.r i = 0 := by
  rw [d.none];simp [Quiet]

end Order
end FastLDMI.Arms.Dag
