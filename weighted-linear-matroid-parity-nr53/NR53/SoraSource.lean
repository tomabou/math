import NR53.SoraCore
import NR53.TernCost
import NR53.BranchZoneStatic

/-! The search directory is computed once at the first state. Its validity persists under the successive stack operations. -/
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
variable {ρ₀ : Fin n → ℕ} {level₀ steps₀ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {r₉ : ControlOut F}

structure Along (w : Look R x P) (x₀ : Cabinet F) (d : ℕ) : Prop where
  initial : Ordered n x₀
  present : Ordered n x
  stable : w.Static x₀
  rows : x₀.1.1.1.1.1.2 = x.1.1.1.1.1.2
  bounded : x₀.1.1.1.1.1.2 ≤ n
  short : BranchOrder.Short (BranchOrder.chart n x₀) d

include y in
theorem Along.next (a : Along w x₀ D₆) : Along y x₀ D₆ :=
  ⟨a.initial,a.present.hop w,w.static_next y a.stable a.initial,a.rows,a.bounded,a.short⟩

abbrev Alert (F : Type) :=
  (Mem F × Scope.Plate F) × Alarm.Record × ℕ × Mem (Pile F) × Ids

structure Notified (w : Look R x P) (dim : ℕ) (r : Alert F) : Prop where
  source : r.1.1 = (litData (hopBack x).1.1).2.2.2
  grid : (litData (hopBack x).1.1).2.2.1 = shine dim r.1.2
  events : ∃ π, Output π x r.2.1
  delay : r.2.2.1 = elapsed x
  headers : HeaderReads w r.2.2.2.1
  roots : Log.Listed r.2.2.2.2 w.openingRoots
  bound : r.2.2.2.2.1 ≤ w.openingRoots.card

end NR53.Front.Look.ScanEnv
