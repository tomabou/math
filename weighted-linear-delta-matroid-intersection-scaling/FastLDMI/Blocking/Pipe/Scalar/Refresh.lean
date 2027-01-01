import FastLDMI.Blocking.Pipe.Scalar.PageMass

/-! A physical refresh first resets the designated columns from the input mask, then invokes the forward pass. All other cursors preserve their prior credit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

variable {x₀ : Pulse n}

variable {Y₀ Y₁ : State n ℓ N} {z₀ z₁ : Pages n ℓ}

def refresh (w : Screen n ℓ N V W K) (P S H : Finset (Fin N)) (b : Pages n ℓ) :
    Result (State n ℓ N) :=
  let q := replenish w.layout w.steps H b
  let y := w.recompute P S q.value
  ⟨y.value,fetch1+callWith 4+q.cost+callWith 4+y.cost+produce 1⟩

def ReadyFor (w : Screen n ℓ N V W K) (P S R H : Finset (Fin N)) (b : Pages n ℓ) :=
  w.Cover P S R (reload w.layout w.steps H b)

theorem refresh_ok (e : w.ReadyFor P S R H z₀) (g : w.Price t δ r) (d : w.Good P S R) :
    (w.refresh P S H z₀).value.live = R ∧
    w.Exact P S R (w.refresh P S H z₀).value.page := by
  simp only [refresh,replenish_eq]
  exact recompute_ok e g d

theorem reload_time (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N))
    (b : Pages n ℓ) :
    fetch1+callWith 4+(replenish l steps H b).cost+callWith 4+produce 1 ≤
      100*(N+1) := by
  have h : ℓ ≤ N := (Nat.le_mul_of_pos_left _ l.positive).trans l.covers.le
  simp only [replenish_eq,mul_add]
  rw [←mul_assoc ℓ n,mul_comm ℓ n,l.covers]
  scalar_charges

theorem refresh_raw (e : w.ReadyFor P S R H z₀) (g : w.Price t δ r)
    (d : w.Good P S R) (v : 0 < ℓ) :
    (w.refresh P S H z₀).cost*(w.table.group*n) +
      total t w.steps (w.refresh P S H z₀).value.page ≤
    (fee t w.steps ℓ n + 100*(N+1))*(w.table.group*n) +
      total t w.steps z₀ + allowance t w.steps n*H.card := by
  have b := recompute_time e g d v
  have h := reload_mass (steps:=w.steps) (t:=t) w.layout H z₀
  have y := Nat.mul_le_mul_right (w.table.group*n) (reload_time w.layout w.steps H z₀)
  simp only [refresh,replenish_eq,add_mul] at y ⊢
  omega

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
