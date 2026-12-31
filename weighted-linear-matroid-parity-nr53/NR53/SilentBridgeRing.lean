import NR53.SilentHopData
import NR53.WaitMarksPrograms
import NR53.LadderLate

/-! The projected refill has the original priority queue and leaves all attention marks intact. -/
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
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}

def settings (x : Cabinet F) (n β J : ℕ) (G : Log.Book) (v : Badge) (base : Mem ℕ) :
    Splice.Settings F :=
  (printer x n β J G,shelf x,v,base)

def InLine (J : ℕ) (G : Log.Book) (f : LineUp F) :=
  w.TracksMarks J G f.1.2.1 f.1.2

set_option maxHeartbeats 550000 in
theorem ring_represented (a : w.InLine J G f₀) (h : Splice.Settings F) (d : Front.Data F) :
    w.InLine J G (reawaken d h f₀) ∧
    frontOf d (reawaken d h f₀) = refillResult d f₀.1.1 h.1.2.2.2.2 (frontOf d f₀) := by
  refine ⟨a,?_⟩
  have r : (ringAt (tableOf d f₀) h.1.2.2.2.2 f₀.2.2.1).1.2 = f₀.1.2.1 := by
    unfold ringAt;split <;> rfl
  unfold frontOf reawaken refillResult install
  dsimp only
  rw [r]
  rfl

theorem line_bit (i : Fin n) (e : keyOf f₀ = i.val) :
    rowAtKey (settings x n β J G cert base) f₀ = w.dye i := by
  unfold rowAtKey
  rw [e]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,w.side_of_row];rfl)

theorem change_line (h : Log.Shows J S G σ w.ranksIn ρ)
    (a : w.InLine J G f₀) (β : ℕ) (v : Badge) (base : Mem ℕ) :
    let y := marksAt (settings x n β J G v base) f₀
    w.TracksMarks J G y.1 y :=
  w.changed_index h a (keyOf f₀) β

end NR53.Front.Look
