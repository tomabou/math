import NR53.LaneState

/-! Identify the computed correction with the event-time linear map without reading the interior matrix of any branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}

def laneInput (x : Cabinet F) (n : ℕ) (base : Mem ℕ) : LaneInput F :=
  (setup x n (logFactor n),litData (hopBack x).1.1,base,
    (hopBack x).1.1.1.2,x.2,elapsed x)

def flagsAt (x : Cabinet F) (n : ℕ) :=
  lightFlags (setup x n (logFactor n)) (litData (hopBack x).1.1)

def awardAt (x : Cabinet F) (n : ℕ) (base : Mem ℕ) :=
  priorityAt (setup x n (logFactor n)) (litData (hopBack x).1.1) base

theorem lane_head (i : Fin n) (β : ℕ) :
    stageKey (setup x n β) i.val = (w.guide.stage.pin i).val :=
  w.pin i

theorem lane_child (i : Fin n) :
    (litData (hopBack x).1.1).2.1 i.val = (w.peel.pin i).val :=
  w.next.root.lit.hub i

theorem lane_coeff (i : Fin n) (β : ℕ) :
    releasedCoeff (setup x n β) x.2 (elapsed x) i.val = w.peel.coeff i := by
  rw [← w.registered.scale,scaleBack,w.written]
  change (if wideAt (contact x) i.val then 0 else if rateAt (contact x) i.val = 0
    then 0 else if decide (0 < (piles n x i).1) && decide ((piles n x i).1 = elapsed x)
    then (Pile.top (piles n x i)).2.2.1 else 0) = _
  rw [install]
  by_cases u : wideAt (contact x) i.val = true
  · simp [u]
  by_cases q : rateAt (contact x) i.val = 0 <;> simp [u,q,Pile.top,Pile.resize]

theorem lane_shifts (base : Mem ℕ) :
    w.ShiftsCorrect (instructions (laneInput x n base)).2.2 := by
  intro i
  have t (j : Fin n) : (hopBack x).1.1.1.2 j.val = w.price j := congrFun w.priced j
  change tab _ n _ i.val = _
  rw [tab_in _ _ i.isLt]
  simp only [laneInput,shiftCell,w.lane_head,w.lane_coeff,t]
  rfl

end Look
end NR53.Front
