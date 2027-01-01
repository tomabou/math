import FastLDMI.TS2.Program.Single
import FastLDMI.TS2.Program.Forest

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Program

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin a}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

open Output Planner
variable {b : Ambient.Layout V}

variable {A : Type} {commands : Pulse (Queue a K)}
    {write : State a K → Pulse A} {F : State a K → Prop} {G : A → Prop}

def execute (o : Local.Desk K) (mode : Bool) (N : ℕ)
    (commands : Pulse (Queue a K)) (write : State a K → Pulse A) := do
  let Q ← commands
  let z ← operate o mode N Q
  write z

def cost (N w a E T : ℕ) :=
  Volume.plan w a + 1 + (Volume.run N a E T + 1 + 500*(a+1)^2)

theorem execute_ok (p : 0 < N) (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o mode N a E T)
    (j : commands.Ensures (Target o mode E F) (Volume.plan w a))
    (f : ∀ y, F y → (write y).Ensures G (500*(a+1)^2)) :
    (execute o mode N commands write).Ensures G (cost N w a E T) := by
  unfold execute
  exact j.then_do fun _ r => (operate_ok p b h k r).then_do f

theorem cost_le (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o mode N a E T) (s : Fintype.card V ≤ w) :
    100 + cost N (Fintype.card V) a E T ≤ Rates.full N w a E T := by
  apply le_trans _ (Volume.total b h k.local_ok.space s)
  unfold cost Volume.trace
  omega

end Program

end
end FastLDMI.TS2
