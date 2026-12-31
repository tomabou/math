import NR53.VergeResult

/-! The split labels and two-sided passive directory are absent from this input. -/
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

variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}

abbrev Outer (F : Type) :=
  (((ℕ × ℕ) × Mem F) × Splice.Manual F) ×
    (Scope.Plate F × ℕ) × Alarm.Record × (Mem ℕ × Reserve.Index) × Mem Bool × Mem Bool
abbrev Trim (F : Type) := Outer F × (MemoRef × Mem ℕ) × Mem ℕ × Ids
abbrev Layers := Filing × SortedSides
abbrev StartParts (F : Type) := Trim F × Mem (Pile F) × Layers
abbrev SplitState := Filing × Reserve.Shelf
abbrev Middle (F : Type) := StartParts F × SplitState

def extractPlan (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids) : Trim F :=
  ((((c.chart.1,c.chart.2.2.2),c.book),(c.plate,c.dim),c.events,
    (c.top,c.lit),flagsAt x n,c.flip),(c.saved,c.pins),tips,roots)

def rebuild (a : Trim F) (f : Filing) (q : SortedSides) : Packet F :=
  let b := a.1
  ((((b.1.1.1,f.1,fun _ _ => 0,b.1.1.2),b.1.2),b.2.1,b.2.2.1,q.2,b.2.2.2),a.2)

def pulling (z : StartParts F) : PullIn F :=
  let v := z.1.1.2.2.2.1
  (z.2.2.1,z.2.1,v.1,v.2,z.1.2.2.2)

def lightUp (z : Middle F) :=
  let a := z.1.1.1
  transition a.1.1.1.2 z.1.2.2.1 z.2.1 z.1.2.2.1 a.1.2.1.1.2 z.1.2.2.2 z.2.2.1

def beforeRun (z : StartParts F) :=
  let a := releaseFiles (pulling z)
  (a,rebuild z.1 a.1 (repaint (lightUp (z,a))))

end NR53.Front.Look.ScanEnv
