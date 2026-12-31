import NR53.SilentBeatCycle
import NR53.LadderRun

/-! Two decreasing measures suffice even on a branch which discards input without any mathematical movement. -/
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

theorem cycle_decreases (m : w.CycleTick a₀ ρ N B names d β L V pₐ r_b u v₃ p p' S T₁ yₐ y_b b t j k₂ j₂)
    (q : w.Running d β L u yₐ b V r_b) :
    Prod.Lex (· < ·) (· < ·)
      (3*n-(b+k₂),away n x β d.1 y_b v₃.L (b+k₂)) (3*n-b,away n x β d.1 yₐ u.L b) := by
  have h := m.result.now.bound
  by_cases p : k₂ = 0
  · have r := Interaction.bound w m.action
    rw [p,zero_mul] at r
    have e := m.bill
    have x' := (w.cycle_positive m.run).1
    have f := Running.earn w m.result
    have y := Running.earn w q
    rw [Nat.eq_zero_of_le_zero r,show changeBill β 0 = 0 by simp [changeBill]] at e
    subst k₂
    apply Prod.Lex.right
    unfold away
    omega
  exact Prod.Lex.left _ _ (by omega)

inductive Travel (a : Front.Data F) (h : Policy F) (r : Mem ℕ) :
    Tablet F → Foyer F → Tablet F → Foyer F → ℕ → ℕ → ℕ → Prop where
  | stop {p : Tablet F} {y : Foyer F} : busy y = false →
      Travel a h r p y p y 0 0 0
  | take {p p' v : Tablet F} {y y' z : Foyer F} {t j l c g : ℕ} :
      w.CycleStep a h r p y p' y' t j →
      Travel a h r p' y' v z l c g → Travel a h r p y v z (l+1) (t+c) (j+g)

theorem travel_bound (h : w.Travel a₀ pₐ r_b p yₐ p' y_b l t j) :
    l ≤ t ∧ busy y_b = false := by
  induction h with
  | stop h => exact ⟨le_rfl,h⟩
  | take k _ ih =>
    have h := (w.cycle_positive k).1
    exact ⟨by omega,ih.2⟩

end NR53.Front.Look
