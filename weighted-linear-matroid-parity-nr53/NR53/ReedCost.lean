import NR53.ReedProgram
import NR53.ReedBounds
import NR53.PeakResult

/-! Expose all required arguments by projection. The registration charge uses just the present change bill and the current openings. -/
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

def queueSource : Code F (Packet F × Summary F) (Reserve.Strand.Source F × Cue.Pool × Ids) :=
  .pair (.seq (.pair .fst (.seq .snd (.seq .fst .fst))) extract)
    (.pair (.seq .snd (.seq .snd (.seq .fst (.seq .snd (.seq .snd .fst)))))
      (.seq .fst (.seq .snd (.seq .snd .snd))))

theorem queue_input (a : c.chart = litData (hopBack x).1.1)
    {z : Summary F} (v : z.2 = (c.drawer z.1.1,c.bestList z.1.1)) :
    queueSource.run (c.pack tips roots,z) =
      ((c.source z.1.1,c.poolAt z.1.1,roots),0) := by
  have e : c.chart.2.1 = (litData (hopBack x).1.1).2.1 := by rw [a]
  simp only [queueSource,Code.run,extract_eq e,v,zero_add]
  rfl

include y in
theorem Scanned.front_cost (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids) :
    frontCost (c.source s) (c.poolAt s) roots ≤ 2*c.surcharge roots := by
  have l := p.request_floor y
  have e := p.target_length y r
  have z := c.count_floor
  have a := Nat.le_mul_of_pos_right (240*(c.events.1+ratePairs n x+1)) c.speed_pos
  have b := Nat.le_mul_of_pos_right roots.1 c.speed_pos
  unfold frontCost surcharge
  omega

end NR53.Front.Look.ScanEnv
