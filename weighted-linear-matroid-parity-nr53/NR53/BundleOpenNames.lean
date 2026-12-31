import NR53.BundleOpenPart
import NR53.LadderLaneRule

/-! A short list needs the old pivot, the light axes, the largest child's hub and a maximal saved axis. -/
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

structure Brief (i : Fin n) (base old : Mem ℕ) (d : Ids) : Prop where
  inside : ∀ k, occurs d k → ∃ j : Fin n, j.val = k ∧ w.parts.ofAxis j = w.parts.ofAxis i
  pivot : occurs d i.val
  light : ∀ j : Fin n, w.parts.ofAxis j = w.parts.ofAxis i →
    flagsAt x n j.val = true → occurs d j.val
  head : ∃ j : Fin n, w.parts.ofAxis j = w.parts.ofAxis i ∧ occurs d (w.childHub j).val ∧
    ∀ k : Fin n, w.parts.ofAxis k = w.parts.ofAxis i → base k.val ≤ base j.val
  top : ∀ j, w.parts.ofAxis j = w.parts.ofAxis i → w.savedAt old j →
    ∃ k, w.parts.ofAxis k = w.parts.ofAxis i ∧ w.savedAt old k ∧
      base j.val ≤ base k.val ∧ occurs d k.val

theorem Brief.group (q : w.Brief i₁ base old ids) (l : occurs ids j₁.val) :
    w.parts.ofAxis j₁ = w.parts.ofAxis i₁ := by
  obtain ⟨p,y,g⟩ := q.inside _ l
  exact (Fin.ext y : p = j₁) ▸ g

theorem Brief.covers (q : w.Brief i₁ base old ids)
    (p : w.PriorityRule (flagsAt x n) base r_b)
    (e : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) : occurs ids (w.childHub j₁).val := by
  by_cases t : flagsAt x n j₁.val = true
  · have h : w.afterHubs.ofAxis (w.childHub j₁) = w.afterHubs.ofAxis j₁ := w.afterHubs.own _
    have v := w.parent_of_child h
    exact q.light _ (v.trans e) ((w.flags_together v (congrArg Subtype.val h)).mpr t)
  obtain ⟨j,g,b,m⟩ := q.head
  have a := (p.suffix j₁ j (e.trans g.symm) t (m j₁ e)).2
  rwa [childHub,a]

theorem opening_rate (a : w.guide.active i₁) (h : w.opening (w.parts.ofAxis i₁))
    (e : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) (z : j₁ ≠ i₁) :
    w.guide.velocity j₁ = 1 := by
  have y : w.guide.stage.pin j₁ = i₁ := (show w.guide.stage.pin j₁ = w.guide.stage.pin i₁ from
    congrArg Subtype.val e).trans (w.low_active a (by rw [w.shortening _ h];decide)).2
  rw [w.guide.speed,w.shortening j₁ (e.symm ▸ h),y]
  simp [Ne.symm z]

theorem Brief.direct (q : w.Brief i₁ base old ids)
    (a : w.guide.active i₁) (h : w.opening (w.parts.ofAxis i₁))
    (e : w.parts.ofAxis j₁ = w.parts.ofAxis i₁)
    (z : indirect (setup x n β) (flagsAt x n) j₁.val ≠ true) : occurs ids j₁.val := by
  by_cases f : j₁ = i₁
  · subst j₁
    exact q.pivot
  exact q.light _ e (by_contra fun s => z ((w.indirect_iff _).mpr ⟨w.opening_rate a h e f,s⟩))

end NR53.Front.Look
