import NR15.Stairs.Move
import NR15.Root.MdFolioSort
import NR15.Root.MdFolioNext
import NR15.Root.MdRoster
import NR15.Flag.ChimeOpen
import NR15.Blank.Entry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

def Pitch.width (h : Pitch) (i : ℕ) := if i ≤ h.d then h.M i else h.H

abbrev Box (F : Type) :=
  (Scroller F × Binder F) × (TagBase F × Mem Bool) × Mem ℕ

abbrev Maps := Mem ℕ × Mem ℕ
abbrev Cell (F : Type) := Maps × Box F
abbrev Deck (F : Type) := Mem (Cell F)

def box (cold : Part F n) (book₀ : Binder F) (stub : TagBase F)
    (active : Mem Bool) (flags : Mem ℕ) : Box F :=
  ((cold.actual,book₀),(stub,active),flags)

def Large (h : Pitch) (i : ℕ) (P : Parent F I n k a) (cold : Part F n) :=
  ∀ l, Disjoint (P.pieces l).zone cold.shape.hidden →
    Cut.big (Slice.sort h.N h.H (h.far i)) cold.bits (P.pieces l).zone

def Narrow (h : Pitch) (i : ℕ) (cold : Part F n) :=
  i < h.d →
  Slice.Depth n cold.chart (Weave.marked h.N h.H h.b cold.bits cold.chart) (h.depth (i+1))

/-- Witnesses retained across the lifetime of a suspended level. Only the pair
of index arrays and the five components of box occur in the data of a cell. -/
structure Birth (h : Pitch) (i : ℕ) (O : Parent F J n k₀ a) (old : Part F n)
    (D₀ : J → Act F n) (m : ℕ) (book₀ : Binder F) (P : Parent F I n k a)
    (hot cold : Part F n) (base : I → ℕ) (stub : TagBase F)
    (active : Mem Bool) (flags : Mem ℕ) : Prop where
  level : i ≤ h.d
  first : FirstOn cold.bits Set.univ
  lights : h.rows = Rank.lights cold.bits
  limit : m ≤ h.H*h.H
  capture : Above P O D₀ book₀ m
  reserve : Cargo.Reserve P base stub h.N h.H h.a h.b (h.width (i+1)) cold active flags
  inside : Cargo.inside active P.base
  large : Large h i P cold
  narrow : Narrow h i cold
  fresh : FreshCut h i hot
  chime : Link h.N h.H cold hot old (credit P base cold h.N h.H)


end NR15.Stairs
