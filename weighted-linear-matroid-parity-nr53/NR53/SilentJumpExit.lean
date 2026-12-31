import NR53.SilentGateResult

/-! The sparse reader uses only the matrix-free part of the numerical input, and it needs neither a truth flag nor any part of the explicit office. -/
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
open Reserve.Head
variable {M₀ : PriorityTree.Board} {s₂ : Sides} {a₂ : Pointers}

def onDuty (a : Front.Data F) (k : ℕ) (p : Tablet F) : Locator F :=
  ((Reserve.Panel.dropGrid a,k),p)

def switchInput (J : ℕ) (G : Log.Book) (M : PriorityTree.Board) (α : ℕ)
    (a : Front.Data F) (k : ℕ) (p : Tablet F) (s : Sides) (r : Pointers) : Switch F :=
  (((J,G),M,α),(onDuty a k p,s),r)

def toll (k : ℕ) (p : Tablet F) := k + access p.1.1.1

theorem gate_charge {c y : ℕ} (h : w.Stamps u s₂ a₂)
    (z : y ≤ c * Head.rate asleep pathway (switchInput J G M₀ α a₀ k p s₂ a₂)) :
    let j := Reserve.Splice.travel (switchInput J G M₀ α a₀ k p s₂ a₂)
    y + c*(Head.credit s₂ j.1.1*toll k p) ≤ c*((Head.credit s₂ a₂+2)*toll k p + (J+2)) := by
  have b : Head.valid s₂ a₂ := fun v => (h v).1
  have a := Head.charge b (asleep (onDuty a₀ k p))
  dsimp only at a
  change y ≤ c*((Head.work a₂ (Head.shifted (asleep (onDuty a₀ k p)) s₂ a₂))*toll k p + (J+2)) at z
  refine le_trans (Nat.add_le_add_right z _) ?_
  change _ + c*(Head.credit s₂ (Head.shifted (asleep (onDuty a₀ k p)) s₂ a₂)*toll k p) ≤ _
  rw [← a]
  exact le_of_eq (by ring)

/-! The count difference computed in the old file gives exactly the new frontier of the mixed file. -/
theorem gate_result (f : Function.Injective ρ) (d : Log.Shows J S G σ w.ranksIn ρ)
    (a : Log.Cut J G w.ranksIn ρ N α)
    (b : Log.Cut J G w.ranksIn ρ B
      (Head.choose asleep (switchInput J G M₀ α a₀ k p s₂ a₂)).2)
    (h : w.Passed ρ old pins N u names B v₀ p₀) (y : p.1.2.1 = u.next) :
    (Reserve.Splice.travel (switchInput J G M₀ α a₀ k p s₂ a₂)).2 = advanceTo p v₀.next := by
  change advanceTo p (p.1.2.1 + Log.delta J G α
    (Head.choose asleep (switchInput J G M₀ α a₀ k p s₂ a₂)).2) = _
  rw [y,w.jump_delta d a b,w.span_size f h]

end NR53.Front.Look
