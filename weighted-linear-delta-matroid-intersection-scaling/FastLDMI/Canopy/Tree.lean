import FastLDMI.Canopy.Slot

/-! # An edge table with an additional edge of length one -/
open Finset LDMI Sum
namespace FastLDMI.Harvest
open Numeric Numeric.Entry
variable {W : Type} [DecidableEq W] {k : ℕ}

structure Diagram (W : Type) (k : ℕ) where
  d : Slot W k
  parent : Fin k → W
  bit : Fin k → Fin k → Bool
  red : Fin k → Bool
  len : Fin k → ℕ

namespace Diagram
variable (z : Diagram W k)

omit [DecidableEq W] in
def source (e : W) := match z.d.decode e with
  | some i => z.parent i
  | none => z.d.even

def target (e : W) := if e ∈ z.d.edges then e else z.d.even

def span (e : W) := match z.d.decode e with
  | some i => z.len i
  | none => if e = z.d.odd then 1 else 0

def color (y : W) := match z.d.decode y with
  | some j => z.red j
  | none => decide (y = z.d.odd)

omit [DecidableEq W] in
def lower (i : Fin k) (y : W) := match z.d.decode y with
  | some j => z.bit i j
  | none => false

def bits (e y : W) := match z.d.decode e with
  | some i => z.lower i y
  | none => if e = z.d.odd then z.color y else false

def bare : Tree (W ⊕ W) W :=
  ⟨z.d.verts,z.d.edges,z.source,z.target,fun _ => false,z.bits,Sum.elim z.source z.target,z.span⟩

def tree : Tree (W ⊕ W) W := { z.bare with shade := tint z.bare }

@[simp] theorem point_src (i : Fin k) : z.tree.src (z.d.key i) = z.parent i := by
  simp [tree,bare,source]

@[simp] theorem point_dst (i : Fin k) : z.tree.dst (z.d.key i) = z.d.key i := by
  simp [tree,bare,target]

@[simp] theorem point_span (i : Fin k) : z.tree.len (z.d.key i) = z.len i := by
  simp [tree,bare,span]

@[simp] theorem point_bits (i : Fin k) (y : W) : z.tree.side (z.d.key i) y = z.lower i y := by
  simp [tree,bare,bits]

@[simp] theorem root_src : z.tree.src z.d.odd = z.d.even := by
  simp [tree,bare,source,z.d.last]

@[simp] theorem root_dst : z.tree.dst z.d.odd = z.d.odd := by
  simp [tree,bare,target]

@[simp] theorem root_span : z.tree.len z.d.odd = 1 := by
  simp [tree,bare,span,z.d.last]

@[simp] theorem root_bits (y : W) : z.tree.side z.d.odd y = z.color y := by
  simp [tree,bare,bits,z.d.last]

omit [DecidableEq W] in
@[simp] theorem lower_key (i j : Fin k) : z.lower i (z.d.key j) = z.bit i j := by
  simp [lower]

omit [DecidableEq W] in
@[simp] theorem lower_center (i : Fin k) (b : Bool) : z.lower i (z.d.center b) = false := by
  simp [lower]

@[simp] theorem color_key (i : Fin k) : z.color (z.d.key i) = z.red i := by
  simp [color]

@[simp] theorem color_center (b : Bool) : z.color (z.d.center b) = b := by
  cases b <;> simp [color,Slot.center,z.d.first,z.d.last,z.d.apart]

structure Right (z : Diagram W k) : Prop where
  valid : ∀ i, z.parent i ∈ z.d.verts
  same : ∀ i, z.color (z.parent i) = z.red i
  edge : ∀ i j, z.bit i j ↔ i = j ∨ z.lower i (z.parent j)
  out : ∀ i, z.lower i (z.parent i) = false

end Diagram
end FastLDMI.Harvest
