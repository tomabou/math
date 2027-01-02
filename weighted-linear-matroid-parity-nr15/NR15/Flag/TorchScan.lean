import NR15.Flag.TorchRegion
import NR15.Flag.TorchCash
/-! Sparse reverse propagation with the untouched portion of a
dual row shared between successive operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

abbrev Plan (F : Type) := Fold.Book F × Mem ℕ × Mem (Page F × Page F)
abbrev Want (F : Type) := Plan F × ℕ × Bool
abbrev Loop (F : Type) := Want F × ℕ
abbrev Brush (F : Type) := Page F × Bool

def size (B : Plan F) := B.1.2.1
def atSlot (y : Loop F) := y.1.1.2.1 y.2
def pairAt (y : Loop F) := y.1.1.2.2 (atSlot y)
def below (y : Loop F) := Above.test y.1.1.1 y.1.2.1 (atSlot y)
def ink (y : Loop F) : Brush F := ((pairAt y).1,below y)
def chalk (y : Loop F) : Brush F :=
  ((pairAt y).2,below y && (y.1.2.2 || decide (y.1.2.1 ≠ atSlot y)))
def reach (z : Brush F) := if z.2 then seats z.1 else (0,fun _ => 0)
def applyAt (z : Brush F) (b : Mem F) :=
  emit (reach z) id (downAt (z.1,b)) b

def zeroAt (y : Want F) := start (y.1.2.2 y.2.1).1
def change (y : Loop F × Mem F) :=
  applyAt (ink y.1) (applyAt (chalk y.1) y.2)
def scanAt (y : Want F) := inner change zeroAt y
def original (y : Want F) := scanAt y (size y.1)
def effort (y : Loop F) := (reach (ink y)).1 + (reach (chalk y)).1
def total (y : Want F) := ∑ i ∈ range (size y.1), (effort (y,i)+1)

theorem apply_skip (P : Page F) (V : Mem F) : applyAt (P,false) V = V := rfl

variable {z : Brush F} {B : Plan F}
theorem apply_off (d : Fold.Names (seats z.1) S) (b : i₀ ∉ S) :
    applyAt z V i₀.val = V i₀.val := by
  rcases z with ⟨P,_|_⟩
  · rfl
  exact emit_off d (dest:=id) Fin.val_injective b

theorem Gauge.apply {n : ℕ} (d : Gauge x s E P S j₀ u n α)
    (a : Trace E S (fun _ => u) φ V) :
    Trace E S α φ (applyAt (P,true) V) := by
  intro i w
  have p : applyAt (P,true) V i.val = downAt (P,V) i.val :=
    emit_on d.names (dest:=id) Fin.val_injective w
  have q : down (P,V) i.val = downAt (P,V) i.val :=
    emit_on d.names (dest:=id) Fin.val_injective w
  exact p.trans (q.symm.trans (d.down_row a _ w))

structure Certified (x : Cabinet F) (s : Fin N → ℤ) (E : Pullback F N)
    (p : Level.Sound N x) (B : Plan F) : Prop where
  book : B.1 = Fold.book x
  order : B.2.1 = queue x
  heavy : ∀ q : Slot x, Gauge x s E (B.2.2 q.val).1 (Fold.Core p q) (hub p q)
    (bot q) (bot q+1) (fun _ => bot q+1)
  pale : ∀ q : Slot x, Gauge x s E (B.2.2 q.val).2 (Body p q) (hub p q)
    (top q) (bot q) (Flood.entry p q)

end NR15.Flag.Aux.Torch
