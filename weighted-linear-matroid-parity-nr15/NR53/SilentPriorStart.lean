import NR53.SilentPriorMask
import NR53.PlainMemoPick

/-! A surviving part needs no bin enumeration, including at an obstructed old rank. -/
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

def solitary (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F) (i : ℕ)
    (m : Log.Marks) (s : Sides) :=
  let d := seedDesk a c p i
  singletonLine d m i (wideMask a c.2.2.2 d) s

set_option maxHeartbeats 900000 in
theorem begin_prior (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (r : w.Memorized ρ base (oldRead p.2.1.1.1)) (y : w.Indexed (oldRead p.2.1.1.1) p.2.1.1.2)
    (n₀ : w.Names ρ (ρ i₁) u names) (end₀ : w.Stops ρ Z₀ (ρ i₁) u b)
    (q : w.Account d β (w.eligible ρ Z₀ (ρ i₁)) u zₐ b V)
    (s : w.Watches (w.eligible ρ Z₀ (ρ i₁)) u sₐ)
    (h : w.Houses ρ (ρ i₁) (ρ i₁) names u S β p) (a' : InputOK w.afterHubs a₀)
    (r₀ : Mem ℕ) (board : PriorityTree.Board) :
    let A := w.eligible ρ Z₀ (ρ i₁+1)
    let l := solitary a₀ (setup x n β) p i₁.val (zₐ.1.2,board) sₐ
    ∃ v k, w.OrdinaryStart i₁ u v k ∧ w.UsesMemo (oldRead p.2.1.1.1) p.2.1.1.2 names i₁ u v ∧
      Delayed.Chain w.afterHubs A w.fixedOld u v k ∧ w.afterHubs.permits v.M i₁ ∧
      w.Houses ρ (ρ i₁) (ρ i₁+1) names v S β l.1.1 ∧
      w.Running d β A v (frontOf a₀ l) (b+k) V r₀ := by
  obtain ⟨v,k,j,y',l,t,e,asleep⟩ := w.prepare_named g m f a c r y n₀ end₀ q.good
  have h₀ := w.house_drop (w.start_house g m a c end₀ r y h a' q.good.frame j y' t) f a
  have g₀ := l.good (w.lift_cut g m q.good end₀.done)
  exact ⟨v,k,j,y',l,t,h₀,w.solo_running g m f c q end₀.done s h₀ a' j l t e asleep
    (fun b => (w.wideMask_spec g₀.frame h₀ a' b).mp) r₀ board⟩

end NR53.Front.Look
