import NR53.SilentBridgeRing
import NR53.JaySetting

/-! The logical reply may use a fresh proof office. Project to the stored part of the reply and identify the signal list on that projection. -/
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

theorem frame_sent {s : Station F}
    (yes : permit (tableOf a₀ f₀) (rulesOf h₁) = true)
    (mark : s.2 = (marksAt h₁ f₀).1) :
    let z : Reserve.Queue F := (s,ids,(queueAt a₀ h₁ f₀).2)
    frontOf a₀ (accepted a₀ h₁ f₀ p' ids) =
      offerResult a₀ p' z (rulesOf h₁) (priorityOf a₀ h₁) (frontOf a₀ f₀) := by
  dsimp only [offerResult,signalAfter,frontOf]
  rw [ite_eq_left yes]
  dsimp only [install]
  rw [mark]
  rfl

theorem hop_sent {s : Station F}
    (m : 0 < f₀.2.1.1.1)
    (yes : permit (tableOf a₀ f₀) (rulesOf h₁) = true)
    (mark : s.2 = (marksAt h₁ f₀).1)
    (name : keyOf f₀ = i₁.val) (bit : rowAtKey h₁ f₀ = w.dye i₁)
    (tr : Transmission a₀ f₀.1.1 s.2 h₁.1.2.2.2.2 i₁.val (w.dye i₁)
      (queueAt a₀ h₁ f₀).1 t p' ids) :
    Hop a₀ h₁ f₀ (accepted a₀ h₁ f₀ p' ids)
      (checkFee a₀ h₁ f₀ + receipt h₁.1.2 s i₁.val t +
        extraSide (rulesOf h₁) (frontOf a₀ f₀))
      (Log.placeCost (insertion f₀.1.1 i₁.val (w.dye i₁))) := by
  have r : approval a₀ h₁ f₀ t p' ids := by
    rw [approval,← mark,name,bit]
    exact tr
  have y := Hop.accept m yes r
  unfold acceptFee fileFee at y
  rw [← mark,bit,name] at y
  dsimp only [extraSide,frontOf]
  rw [ite_eq_left yes,show Reserve.target (tableOf a₀ f₀) = i₁.val from name]
  exact y

/-! Every legal compact controller step is realized by the two tests on the stored state. In particular the old mark board is updated on a full admission. -/
set_option maxHeartbeats 900000 in
theorem realize_cycle (packetFiles : w.Docket) (e : Log.Shows J S G σ w.ranksIn ρ)
    (a : w.InLine J G f₀)
    (step : let h := packetFiles.settingsAt β J G cert base
            w.CycleStep a₀ (rulesOf h) (priorityOf a₀ h) f₀.1.1 (frontOf a₀ f₀) p' y_b t j) :
    ∃ f', Hop a₀ (packetFiles.settingsAt β J G cert base) f₀ f' t j ∧
      w.InLine J G f' ∧ f'.1.1 = p' ∧ frontOf a₀ f' = y_b := by
  let h := packetFiles.settingsAt β J G cert base
  cases step with
  | ring u l =>
    have g := w.ring_represented a h a₀
    exact ⟨_,.ring u l,g.1,rfl,g.2⟩
  | next u r =>
    cases r with
    | skip y =>
      refine ⟨takeOff a₀ h f₀,?_,a,rfl,?_⟩
      · rw [extraSide,ite_eq_right y,Nat.add_zero]
        exact .drop u y
      rw [offerResult,signalAfter,ite_eq_right y]
      rfl
    | @send s ids k p i yes name y tr =>
      change keyOf f₀ = i.val at name
      have g : s.2 = (marksAt h f₀).1 := by
        change s.2 = Reserve.allowEntry h.1.2 f₀.1.2.1 (keyOf f₀)
        rw [name];exact y
      exact ⟨Splice.accepted a₀ h f₀ _ ids,w.hop_sent u yes g name
        (w.line_bit (cert:=cert) (base:=base) _ name) tr,w.change_line e a β cert base,rfl,frame_sent yes g⟩

end NR53.Front.Look
