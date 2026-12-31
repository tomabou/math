import NR53.ReedCost
import NR53.ReedDiff

/-! Produce the change index with no enumeration of the old or new set of active coordinates. -/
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

theorem list_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F × Summary F) Reserve.Shelf) (C : ℕ),
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {z : Summary F},
      c.chart = litData (hopBack x).1.1 → z.2 = (c.drawer z.1.1,c.bestList z.1.1) →
      let a := p.run (c.pack tips roots,z)
      a.1 = c.changesAt z.1.1 roots ∧
      a.2 ≤ C*frontCost (c.source z.1.1) (c.poolAt z.1.1) roots := by
  obtain ⟨p,C,t⟩ := frontier_program F
  refine ⟨queueSource.seq p,C,?_⟩
  intro n U H _ D R x P w c tips roots z h v
  simp only [Code.run,queue_input h v,zero_add]
  exact t (c.source z.1.1) (c.poolAt z.1.1) roots

/-! Attach both lists to the scan output, retaining their common frontier for subsequent updates. -/
abbrev ChangeSet := Reserve.Shelf × Reserve.Shelf
abbrev RecordOut (F : Type) := Summary F × Reserve.Shelf × ChangeSet

def flipper (v : Code F (Log.Book × Log.Book × Ids) ChangeSet) :
    Code F ((Packet F × Summary F) × Reserve.Shelf) ChangeSet :=
  let a : Code F ((Packet F × Summary F) × Reserve.Shelf) (Packet F) := .seq .fst .fst
  let b : Code F ((Packet F × Summary F) × Reserve.Shelf) (Summary F) := .seq .fst .snd
  let g := a.seq (Code.fst.seq (Code.fst.seq (Code.snd.seq (Code.fst.seq (Code.fst.seq .snd)))))
  let h := b.seq (Code.fst.seq (Code.snd.seq .fst))
  (g.pair (h.pair (.seq .snd .fst))).seq v

def recordKeys (p : Code F (Packet F × Summary F) Reserve.Shelf)
    (v : Code F (Log.Book × Log.Book × Ids) ChangeSet) :
    Code F (Packet F × Summary F) (Reserve.Shelf × ChangeSet) :=
  (Code.id.pair p).seq (.pair .snd (flipper v))

theorem recordKeys_run (p : Code F (Packet F × Summary F) Reserve.Shelf)
    (v : Code F (Log.Book × Log.Book × Ids) ChangeSet) (z : Summary F) :
    let a := p.run (c.pack tips roots,z)
    let b := v.run (c.tree,z.1.2.1,a.1.1)
    (recordKeys p v).run (c.pack tips roots,z) = ((a.1,b.1),a.2+b.2) := by
  simp only [recordKeys,flipper,Code.run,zero_add]
  rfl

end NR53.Front.Look.ScanEnv
