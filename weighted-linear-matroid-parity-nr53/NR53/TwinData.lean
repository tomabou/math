import NR53.MinorBatch
import NR53.TwinBook

/-! Representation of a single sparse transition. Two support lists, one by column and one by row, expose the scalar inputs to the transfer. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

open Beta TreeBasis

structure Layer (F : Type) [Field F] where
  P : Type
  Q : Type
  C : Type
  Y : Type
  [dc : DecidableEq C]
  [dq : DecidableEq Q]
  groups : Groups P Q
  p : P → ℕ
  c : C → ℕ
  ip : Function.Injective p
  ic : Function.Injective c
  extra : List P
  valid : ∀ u, u ≠ groups.rep (groups.key u) → u ∈ extra
  cols : List C
  cover : ∀ x, x ∈ cols
  rows : List Q
  active : Q → Bool
  b : Q → Y → F
  live : ∀ q, active q = true ↔ Beta.Live b q
  dead : ∀ q, ¬Beta.Live b q → q ∈ rows
  M : P → C → F
  same : ∀ u, M (groups.rep (groups.key u)) = M u
  D : C → List (ActiveRows b id)
  S : Q → List C
  d : HubCut.Supports (Beta.restrict (M ∘ groups.rep) id b) D
  nd : ∀ i, (S i).Nodup
  support : ∀ i v, v ∈ S i ↔ (M ∘ groups.rep) i v ≠ 0
attribute [instance] Layer.dc Layer.dq

namespace Layer
variable (g : Layer F)
def q (x : g.Q) := g.p (g.groups.rep x)
def rc (x : ActiveRows g.b id) := g.q x.val

omit [DecidableEq F] in
theorem iq : Function.Injective g.q :=
  g.ip.comp g.groups.exactKey.injective
end Layer

abbrev Layout (F : Type) :=
  ((Grid F × Mem (Data ℕ)) × Mem (Data ℕ) × Mem Bool) × (Mem Bool × Mem ℕ) ×
  Data ℕ × Data ℕ

structure Reads (g : Layer F) (x : Layout F) : Prop where
  matrix : ∀ i v, x.1.1.1 (g.q i) (g.c v) = g.M (g.groups.rep i) v
  col : ∀ v, x.1.1.2 (g.c v) = Reel.image 0 g.rc (g.D v)
  row : ∀ i ∈ g.rows, x.1.2.1 (g.q i) = Reel.image 0 g.c (g.S i)
  present : ∀ v, x.1.2.2 (g.c v) = true ↔ g.D v ≠ []
  marks : ∀ i, x.2.1.1 (g.q i) = g.active i
  key : ∀ i, x.2.1.2 (g.p i) = g.q (g.groups.key i)
  rows : x.2.2.1 = Reel.image 0 g.q g.rows
  extra : x.2.2.2 = Reel.image 0 g.p g.extra

structure Stage (F : Type) [Field F] where
  g : Layer F
  x : Layout F
  h : Reads g x
  upper : List (g.C × g.C)

namespace Stage
variable (s : Stage F)

def plot : Plot F :=
  ⟨s.g.C,ActiveRows s.g.b id,s.g.c,s.g.ic,s.upper,s.g.D,_,s.g.d,_,s.h.present⟩
def sheet : Sheet F :=
  ⟨ActiveRows s.g.b id,s.g.C,s.g.rc,s.g.c,
    s.g.iq.comp Subtype.val_injective,s.g.ic,_,s.g.D,s.g.d,
    s.x.1.1.1,s.x.1.1.2,fun i => s.h.matrix i.val,s.h.col⟩
def forest : Forest F :=
  ⟨s.sheet,s.plot.forest,s.plot.selected.2,s.g.cols,s.g.cover⟩
def batch : Batch F :=
  ⟨s.forest,⟨_,s.plot.selected.1⟩,s.g.Q,s.g.q,s.g.M ∘ s.g.groups.rep,s.g.S,s.x.1.1.1,
    s.x.1.2.1,s.g.rows,s.h.matrix,s.h.row,s.g.nd,s.g.support⟩
def out := transfer (Beta.restrict (s.g.M ∘ s.g.groups.rep) id s.g.b) s.g.D s.plot.forest
  (s.g.M ∘ s.g.groups.rep) s.g.S s.g.rows

end Stage

end NR53.Transfer
