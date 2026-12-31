import Rank2.Forest.RowGroups

/-! Use the five decoded masks as the index type of the main basis
extension. The constructor below has no guard that compares them with
the specification. They determine the actual number and source of all
rows passed to the extension code. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Epoch.RowDirectory
open BudgetCode Charge

variable {m p : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s} {D : Swing e}

structure Sets (D : Swing e) where
  state : Fin m → Bool × Bool
  up : Support m
  prior : Finset s.origin.nodes
  before : Finset s.Y.nodes
  after : Finset D.Z.nodes

abbrev Sets.More (R : Sets D) :=
  Added (fun i => (R.state i).1) (fun i => (R.state i).2) × Fin 2

abbrev Sets.Rows (R : Sets D) :=
  Line e.size ⊕ R.More ⊕ R.More ⊕ ({i // R.up i = true} × Fin 2) ⊕
    ↥R.prior ⊕ ↥R.before ⊕ ↥R.after

def required (D : Swing e) : Sets D :=
  ⟨membership D,rise s.Y D.Z,Link.extras D.H,queued D,unpaired D⟩

theorem rows_eq (D : Swing e) : (required D).Rows = D.Incoming := rfl

def build (D : Swing e) : Select A (Sets D) :=
  (active D).bind fun t =>
  (taller s.Y D.Z).bind fun u =>
  (filterMask (Meter.charge D.H)).bind fun a =>
  (filterMask (mark D)).bind fun b =>
  (missing D b).bind fun c => .label ⟨t,u,a,b,c⟩

def price (m : ℕ) := 110*m*levels m

theorem built (g : Gauge K) (x : A K) (D : Swing e) :
    Selects g (build D) x (fun r => r = required D) (price m) 0 := by
  have h₁ := filter_ok (Meter.charge_ok g x D.H) (size_nodes s.origin)
  have h₂ := filter_ok (marked_ok g x D) (size_nodes s.Y)
  refine ((active_ok g x D).bind
    (v:=38*m*levels m+(m*6+(m*8+47*m*levels m))) (b:=0) ?_).weaken ?_ le_rfl
  · rintro _ rfl
    refine (taller_ok g x s.Y D.Z).bind (b:=0) ?_
    rintro _ rfl
    refine h₁.bind (b:=0) ?_
    rintro _ rfl
    refine h₂.bind (b:=0) ?_
    rintro _ rfl
    refine (missing_ok g x D).map ?_
    rintro _ rfl
    rfl
  have h : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold price
  ring_nf at h ⊢
  omega

end Epoch.RowDirectory
end Rank2.Forest
