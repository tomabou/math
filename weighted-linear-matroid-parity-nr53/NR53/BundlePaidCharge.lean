import NR53.BundleArrivalOpen
import NR53.BundleArrivalSparse
import NR53.BundleOpenWide
import NR53.BundleIntakeCost

/-! Restore exact physical indices and pointers, and bound internal work by the short batch and actual tests. -/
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
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem Opens.account
    (z : w.Opens a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ u v₃ b t j k j₂ ids f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : w.guide.active i₁) (c : w.opening (w.parts.ofAxis i₁))
    (l : w.AtRest d β ρ Z₀ (ρ i₁) u b V S names a₀ J G (shown b₀ f₂))
    (a' : InputOK w.afterHubs a₀) (e : man.1.2.1.2.2.2 = β) (idx : Bundle.Indexed f₂.2)
    (st : w.Stamps u f₂.2 ptr) :
    let y := oldOutput a₀ man f₂ i₁.val f₁
    let p := pullBack (enroll b₀ f₂.2 ids) y.2 ptr
    w.Process (w.eligible ρ Z₀ (ρ i₁+1)) (priorityOf a₀ (priorMap man f₂ i₁.val)) u v₃ k j₂ ∧
    w.Amortized β ρ (ρ i₁) u f₂ (ρ i₁+1) v₃ y t (2*ids.1+1) j₂ ∧
    Organized b₀ y.2 ∧ Bundle.Indexed y.2 ∧
    w.Stamps v₃ y.2 p ∧ Head.credit y.2 p ≤ Head.credit f₂.2 ptr + 2*ids.1 := by
  obtain ⟨_,v,_⟩ := Traversed.logical z
  obtain ⟨_,path,_⟩ := Traversed.run z
  have line := w.lift_cut g m l.state.good l.stop.done
  have h := w.opening_hot g m f c l.stop v.state.now.good
  have y := w.house_drop (i₁:=i₁) l.house f a
  have drop : #(w.unpassed ρ (ρ i₁)) ≤ #(w.unpassed ρ (ρ i₁+1))+1 :=
    (w.unpassed_card f a).symm.le
  have pp : Head.Filtered (enroll b₀ f₂.2 ids) f₁.2.2.2 := path.filtered
  refine ⟨v.history,?_,Traversed.organized z,path.indexed (idx.enroll b₀ ids),
    w.shift_stamps (w.entered_stamps st b₀ ids) pp line (Process.chain w v.history),
    (pull_credit pp _).trans (enroll_credit idx b₀ ids _)⟩
  exact w.sparse_bill (f₂:=f₂) (f₃:=oldOutput a₀ man f₂ i₁.val f₁) (i:=ids.1)
    (sₐ:=enroll b₀ f₂.2 ids) (p:=withdraw f₂.1.1 i₁.val)
    (uₐ:=openingMail a₀ (priorMap man f₂ i₁.val) (withdraw f₂.1.1 i₁.val)
      f₂.1.2.1 (flagsAt x n) ids) z line h y a' e drop rfl rfl
    (enroll_size idx b₀ ids) (open_length ..)

/-! Rescale the new short-list charge with the same access rate as the existing ranked search. -/
theorem intake_charge
    (r : w.Traversed a₀ h₁ b₀ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (l : lineHeight f₀ = pauseHeight f₂) (y : Mem Bool) (ids : Ids) (ℓ : ℕ) :
    let H := pauseHeight f₂
    intakePrice f₂ f₀ h₁ ℓ y ids t j + prepay H T₁ ≤
      (t+2+volume f₂.1.2.1 h₁ y ids)*explicitRate h₁.1.2.2.2.2 h₁.1.1.1 H ℓ + prepay H S := by
  let R := explicitRate h₁.1.2.2.2.2 h₁.1.1.1 (pauseHeight f₂) ℓ
  have e := Traversed.fee w r ℓ
  have z : lineRate h₁ f₀ ℓ + 2*perInsert (pauseHeight f₂) = R := by
    unfold R explicitRate lineRate perTest lengthFee
    rw [show f₀.1.1.1.1.1 = _ from l]
  rw [l,z] at e
  let q := volume f₂.1.2.1 h₁ y ids
  have y₀ : loadPrice f₂ h₁ ℓ y ids ≤ (q+1)*R := by
    apply Nat.mul_le_mul_left
    unfold scaleProbe perTest lengthFee R explicitRate pauseHeight
    omega
  change lineTime h₁ f₀ ℓ t j + 1 + loadPrice f₂ h₁ ℓ y ids + prepay (pauseHeight f₂) T₁ ≤
     (t+2+q)*R + prepay (pauseHeight f₂) S
  rw [show t+2+q=t+1+(q+1) by omega, Nat.add_mul (t+1)]
  omega

end NR53.Front.Look
