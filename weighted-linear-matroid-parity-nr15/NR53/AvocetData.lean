import NR53.PetrelResult

/-! The input layout lists the handles required by a sparse event. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}
variable {s₉ : TimedOut F} {p₉₀ : GroupPanel F}

abbrev LeafIn (F : Type) :=
  ((((ℕ × Borders.Lines) × Mem (Pile F) × Layers) ×
    ((((ℕ × ℕ) × Mem F) × Bins × Mem ℕ) × (Scope.Plate F × ℕ) × Alarm.Record) ×
    (MemoRef × Mem ℕ) × Mem ℕ × Ids) × TagTable × Mem ℕ) ×
    ((ℕ × Log.Book) × ℕ × ℕ × Mem ℕ) × PriceClock × GroupPanel F

def leafIn (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids)
    (raw : Mem (Pile F)) (z : Layers) (bs : Borders.Lines) (B : Bins)
    (a : TagTable) (u : Mem ℕ) (clock : PriceClock) (v : GroupPanel F) : LeafIn F :=
  (((((x.1.1.1.1.1.2,bs),raw,z),(((c.chart.1,c.chart.2.2.2),B,c.base),
    (c.plate,c.dim),c.events),(c.saved,c.pins),tips,roots),a,u),
    ((c.J,c.tree),c.β,elapsed x,x.1.1.1.1.2.1),clock,v)

def leafRoots (s : LeafIn F) := s.1.1.2.2.2.2

end NR53.Front.Look.ScanEnv
