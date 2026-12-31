import NR53.WaitMarksLimit
import NR53.GatePaintAdmit

/-! A uniform pair of programs computes reserve data together with the corresponding gate index, at setup and on each candidate admission. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
open OrderTree
variable {J α ω : ℕ} {S : Finset ℕ} {G : OrderTree.Log.Book} {σ : Fin n → Bool}
open PriorityTree
variable {M : PriorityTree.Board} {K : Finset (Fin n)}
variable {o : Ids}

def TracksMarks (J : ℕ) (G : Log.Book) (Q : Reserve.Index) (y : Log.Marks) :=
  y.1 = Q ∧ Reserve.Good Q ∧ Log.blocksAt J G (w.attention Q) y.2

theorem first_index (e : Log.Shows J S G σ w.ranksIn ρ)
    (l : Log.Listed o w.openingRoots) (d : Alarm.Record) (β : ℕ) :
    w.TracksMarks J G (Reserve.seed x.1.1.1.1.1.2 d)
      (Log.firstMarks (printer x n β J G,o,d)) :=
  ⟨rfl,(Reserve.seed_more ..).good Reserve.good_base,w.attention_seed e l d β⟩

theorem changed_index (e : Log.Shows J S G σ w.ranksIn ρ)
    {y : Log.Marks} (r : w.TracksMarks J G Q y) (i β : ℕ) :
    w.TracksMarks J G (Reserve.allowEntry (setup x n β) Q i)
      (Log.admitMarks (printer x n β J G,y,i)) := by
  refine ⟨congrArg (fun a => Reserve.allowEntry (setup x n β) a i) r.1,
    (Reserve.admit_more ..).good r.2.1,?_⟩
  change Log.blocksAt J G (w.attention (Reserve.allowEntry (setup x n β) Q i))
    (Log.admitBoard (printer x n β J G) y.2 i)
  unfold Reserve.allowEntry Log.admitBoard printer
  dsimp only
  split
  · exact r.2.2
  exact w.attention_fan e r.2.2 r.2.1 i β

end NR53.Front.Look
