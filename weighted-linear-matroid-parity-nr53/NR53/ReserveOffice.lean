import NR53.ReserveSettle
import NR53.DelayedZone

/-! An executable state contains two-way time tables, sparse directions and the union arrays. There are no component predicates or vector-space oracles in it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}

abbrev Office (F : Type) := Log F × Dir

def initial (x : Data F) : Office F := (startLog x,clear)
def activate (o : Office F) (i t : ℕ) : Office F := (o.1,openAt o.1.1.1 o.2 i t)

def card (o : Office F) (k i : ℕ) : Header := header o.1.1.1 o.2 k i
def boss (o : Office F) (k i : ℕ) := o.1.2.1 (card o k i).2.1
def climb (o : Office F) (k i : ℕ) : Office F :=
  (o.1,pullDir o.1.1.1 o.2 k i (boss o k i - 1))

def corrected (o : Office F) (k i : ℕ) :=
  adjust o.1.1 i (boss o k i) (card o k i).1

def commit (o : Office F) (q : Index) (k i : ℕ) : Office F :=
  let y := corrected o k i
  (appendLog o.1 y,settle o.1.1.1 o.2 k y (neighbors o.1.1 q y i))

structure Implements (R : Hubs D H) (z : Office F) (k : ℕ)
    (v : Desk F H (Fin n)) : Prop where
  writes : Written R z.1 v.L v.order v.next
  links : Tracks R z.2 v.M k

theorem init_ok (h : InputOK R x₀) (l : logFactor (Fintype.card H) ≤ k) :
    Implements R (initial x₀) k (Desk.init R) := ⟨begin_log _ h,tracks_clear R l⟩

end NR53.Reserve
