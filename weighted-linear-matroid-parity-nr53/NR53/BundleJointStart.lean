import NR53.BundleSeedFlags
import NR53.TraceGridKit

/-! A fresh order tree is calculated from the carried result. Its time, free space and initial potential are certified. -/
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
open Reserve.Recall Skew.Hubs.Guide Classical
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}

/-! The short interface has current scalar fields, previous grid-free output, and the next numerical view. No tree or groups are inputs. -/
section
variable {π₀ : Alarm.Plan} {rec₀ : Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
open OrderTree.Log

def trimPrior (a : SwingInput F) : SwingInput F := ((bareConfig a.1.1,a.1.2),a.2)

def jointAt (x : Cabinet F) (n : ℕ) (base : Mem ℕ) (d : Alarm.Record) (z : Carried F)
    (pl : Scope.Plate F) (r : ℕ) : Joint F := (trimPrior (trimSwing (shortInput x n base d z)),pl,r)

end

end NR53.Front.Look.ScanEnv
