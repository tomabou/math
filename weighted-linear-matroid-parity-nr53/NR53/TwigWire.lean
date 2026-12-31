import NR53.TwigReader
import NR53.AxleIndex
import NR53.AxleWire

/-! Build the implicit parent function after the order pass. The score source is a projection of the original packet. -/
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

def drawer (c : w.ScanEnv) (s : Pause F) : Drawer F :=
  (c.surface s,c.book,c.poolAt s,entries (c.surface s) (c.poolAt s))

abbrev Report (F : Type) := Print F × Surface F
abbrev Results (F : Type) := Print F × Drawer F

def enrich (v : Code F (Surface F × Cue.Pool) (Mem Recall.Label)) :
    Code F (Packet F × Report F) (Results F) :=
  let out : Code F (Packet F × Report F) (Print F) := .seq .snd .fst
  let z : Code F (Packet F × Report F) (Surface F) := .seq .snd .snd
  let b : Code F (Packet F × Report F) (Manual F) := .seq .fst (.seq .fst (.seq .fst .snd))
  let p : Code F (Packet F × Report F) Cue.Pool := .seq out (.seq .snd (.seq .snd .snd))
  out.pair (z.pair (b.pair (p.pair ((z.pair p).seq v))))

def addTable (u : Code F (Packet F) (Report F))
    (v : Code F (Surface F × Cue.Pool) (Mem Recall.Label)) :=
  (Code.id.pair u).seq (enrich v)

theorem addTable_run (u : Code F (Packet F) (Report F))
    (v : Code F (Surface F × Cue.Pool) (Mem Recall.Label))
    (h : ∀ z q, (v.run (z,q)).1 = entries z q)
    (t : (u.run (c.pack tips roots)).1.1.2.2 = payload (c.source (u.run (c.pack tips roots)).1.1.1))
    (e : (u.run (c.pack tips roots)).1.2 = c.surface (u.run (c.pack tips roots)).1.1.1) :
    let z := u.run (c.pack tips roots)
    let s := z.1.1.1
    (addTable u v).run (c.pack tips roots) =
      ((z.1.1,c.drawer s),z.2+(v.run (c.surface s,c.poolAt s)).2) := by
  simp only [addTable,enrich,Code.run,zero_add,e,t,h]
  rfl

end NR53.Front.Look.ScanEnv
