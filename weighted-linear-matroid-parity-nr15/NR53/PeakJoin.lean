import NR53.PeakClipped
import NR53.TwigResult

/-! Attach the keyed winners to the very same scan and account for their additional cost. -/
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
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

abbrev Summary (F : Type) := Print F × Drawer F × Mem ℕ

def addPeaks (p : Code F (Packet F) (Results F)) (b : Code F (Drawer F) (Mem ℕ)) :
    Code F (Packet F) (Summary F) :=
  p.seq (.pair .fst (.pair .snd (.seq .snd b)))

theorem addPeaks_run (p : Code F (Packet F) (Results F)) (b : Code F (Drawer F) (Mem ℕ))
    (f : ∀ z, (b.run z).1 = leaders z)
    (a : (p.run (c.pack tips roots)).1.2 = c.drawer (p.run (c.pack tips roots)).1.1.1) :
    let v := p.run (c.pack tips roots)
    let s := v.1.1.1
    (addPeaks p b).run (c.pack tips roots) =
      ((v.1.1,c.drawer s,leaders (c.drawer s)),v.2+(b.run (c.drawer s)).2) := by
  simp only [addPeaks,Code.run,zero_add,a,f]

end NR53.Front.Look.ScanEnv
