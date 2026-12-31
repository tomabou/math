import NR53.WideLabLedgerCrop
import NR53.ShrinkEdge

/-! Initialize the supported axes, switched prices and a common list of row addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}

section

abbrev Seed := (ℕ × ℕ) × Mem Bool × Mem ℤ × Ids × Mem Ids

namespace Seed
variable (u : Seed)

def size := u.1.1
def rows := u.1.2
def mask := u.2.1
def key := u.2.2.2.1
def localAxes := u.2.2.2.2
def shade (i : ℕ) := if u.mask i then !(decide (i < u.rows)) else decide (i < u.rows)
def tone := tab false u.size u.shade
def fee (i : ℕ) := if u.mask i then 0 - u.2.2.1 i else u.2.2.1 i
def due := tab 0 u.size u.fee
def colors : Palette := (u.tone,enumerate u.tone u.size)
def pages (F : Type) [Field F] := tab (empty F) u.size (fun i => blank F (u.localAxes i) u.due)

def issue (F : Type) [Field F] : Log F := (identity u.size,u.colors,u.key,u.pages F)

end Seed

structure Founded (x : Seed) (B : Base V n) (r : ℕ) : Prop where
  size : x.size = n
  rows : x.rows = r
  mask : ∀ i : Fin n, x.mask i.val = true ↔ ∃ g, B.axis g = i
  roots : Names x.key (fun g => (B.axis g).val)
  localAxes : ∀ g, Listed (x.localAxes (B.axis g).val) (B.area g)
  grades : ∀ g, ∀ i ∈ B.area g, x.2.2.1 i.val = B.price g i
  side : B.side = tones n r

def starter (F : Type) [Field F] (B : Base V n) (g : V) := init F (B.axis g)

theorem starter_valid (F : Type) [Field F] (B : Base V n) (g : V) :
    B.legal g (starter F B g) :=
  Compact.start (B.mem g) _ _

end

/-! Initialization takes one linear pass for each scalar table. -/
theorem paid_issue (a : J → Seed) (h : Budget T)
    (p : ∀ i, ((a i).size:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).issue F) T := by
  let w := Fixed.var (F:=F) (X:=Seed)
  let t := Fixed.var (F:=F) (X:=Seed × ℕ)
  let n := w.fst.fst
  let mask := t.fst.snd.fst.get t.snd
  let raw := t.fst.snd.snd.fst.get t.snd
  let b := t.snd.lt t.fst.fst.snd
  let cost := mask.branch ((Fixed.int 0).minus raw) raw
  let j := Fixed.var (F:=F) (X:=(Seed × Mem ℤ) × ℕ)
  have hn := n.paid a h
  have v := n.payTab (.num 0) t.snd a h p
  have x := n.payTab (.bit false) (mask.branch b.neg b) a h p
  have y := n.payTab (.int 0) cost a h p
  let α := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have l := (hn.pair x).seq (Fixed.left.enumerate (α.fst.snd.get α.snd) _ h p)
  have z := (Paid.input.pair y).seq (Fixed.left.fst.fst.payTab fixed_empty
    (fixed_blank (j.fst.fst.snd.snd.snd.snd.get j.snd) j.fst.snd) _ h p)
  exact (hn.pair (v.pair v)).pair
    ((x.pair l).pair (Paid.input.snd.snd.snd.fst.pair z))

end Ledger

end NR53.Wedge.Spin.Deferred
