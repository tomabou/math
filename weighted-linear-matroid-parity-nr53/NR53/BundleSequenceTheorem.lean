import NR53.BundleFilmPlayer

/-! Certify the consecutive orders using the actual saved snapshots, including the intermediate complete scans. -/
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
variable {π₀ : Alarm.Plan} {d : Alarm.Record} {ds : List Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
variable {film : Film F} {s₀ s₁ : Pocket F} {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {z₁ : Carried F} {q₀ : Reel F} {b₁ : Held.Frame F}
open Skew.Hubs.EndTime Wedge.Ladder
variable {d' : Alarm.Record}

/-! The skip test is one charged flag read. A full invocation also pays for extracting its frame arguments. -/
section
variable (p : Player F) (a : Feed F)

abbrev Copies (F : Type) := Mem (Pocket F)

def Player.history (p : Player F) (a : Feed F) : ℕ → Copies F
  | 0 => fun _ => p.state a 0
  | i+1 => NR53.store (history p a i) (i+1) (p.state a (i+1))

/-! The complete loop includes its first guard, every control step, each snapshot and every selected call. -/

def Player.archiveAt (p : Player F) (a : Feed F) (k : ℕ) : Copies F :=
  NR53.store (p.history a (k-1)) k (p.edge.run (a.1,k)).1

/-! A single Code from the film, skip bits and length to the array of saved states. Boundary programs run on their actual frames. -/

end

/-! The final frame is an actual exhibit of the given film, with the same numbers of rows and axes. -/
section
variable {p₀ : Player F} {s₂ : Mem (Pocket F)}

/-! Uniform execution of all the selected visits from their input film. The number of full visits remains explicit. -/
abbrev ReplayCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (Feed F × ℕ) (Copies F)

end

end NR53.Front.Look.ScanEnv
