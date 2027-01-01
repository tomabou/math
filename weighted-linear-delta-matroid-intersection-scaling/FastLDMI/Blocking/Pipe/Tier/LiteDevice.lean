import FastLDMI.Blocking.Pipe.Tier.LiteRegistry

/-! A charged instruction contains a poll and a read. Compilation into the prefix scheduler only exposes their first-order effects. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {code : Controller L₀ W₀ p}

variable {bill₁ bill₂ : Spool.Bill I}
    {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

structure Device (I P Q R : Type) where
  poll : R → Result (Output I Q R)
  input : R → P → Result R

namespace Device
variable {z : Device I P Q R}

def driver (z : Device I P Q R) : Driver I P Q R :=
  materialize (fun p => (z.input p.1 p.2).value) (fun s => (z.poll s).value)

def permits (L W : ℕ) : Output I Q R → ℕ
  | none => 60000*W
  | some (e,_) => units L e.bill * (60000*W)

theorem lower (L W : ℕ) (r : Output I Q R) :
    60000*W ≤ permits L W r := by
  cases r with
  | none => exact le_rfl
  | some a => exact Nat.le_mul_of_pos_left _ (tick L a.1)

theorem announce (h : z.driver s = .give e₀ r) :
    (z.poll s).value = some (e₀,r) := by
  unfold driver materialize at h
  split at h
  · cases h;assumption
  contradiction

theorem request (h : z.driver s = .need g) :
    (z.poll s).value = none ∧ (∀ x, (z.input s x).value = g x) := by
  unfold driver materialize at h
  split at h
  · contradiction
  cases h;exact ⟨by assumption,fun _ => rfl⟩

structure Rated (L W : ℕ) (z : Device I P Q R) : Prop where
  send : ∀ s, (z.poll s).cost ≤ permits L W (z.poll s).value
  take : ∀ s x, (z.input s x).cost ≤ 60000*W

def controller (z : Device I P Q R) (h : Rated L₀ W z) : Controller L₀ W z.driver where
  look := z.poll
  read := z.input
  look_eq := by
    intro r
    unfold report driver materialize
    dsimp only
    cases (z.poll r).value <;> rfl
  read_eq := fun t => (request t).2
  poll_cost := by
    intro s f t
    have q := h.send s
    rwa [(request t).1] at q
  read_cost := h.take
  send_cost := by
    intro s e t r
    have q := h.send s
    rwa [announce r] at q

theorem push (e : (z.poll s).value = some (e₀,r)) :
    z.driver s = .give e₀ r := by simp only [driver,materialize,e]

theorem pull (e : (z.poll s).value = none) :
    z.driver s = .need (fun x => (z.input s x).value) := by simp only [driver,materialize,e]

end Device

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

