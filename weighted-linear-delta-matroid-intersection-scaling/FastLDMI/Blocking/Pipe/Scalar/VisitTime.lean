import FastLDMI.Blocking.Pipe.Scalar.LaneWalk

/-! Charge a single slab with its exact page replacement, then apply the traversal theorem to all slabs in increasing order. -/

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

def visitFee (t steps group n N : ℕ) :=
  Inquiry.term t steps group n + (180+n*20+N*16)*(group*n)

theorem Visited.bill (e : w.Visited P S R D Y₀)
    (g : w.Price t δ r) (d : w.Good P S R) (a : ∀ i, i ∈ D ↔ i < lane) :
    (w.visit P S lane Y₀).cost*(w.table.group*n) +
      total t w.steps (w.visit P S lane Y₀).value.page ≤
    visitFee t w.steps w.table.group n N + total t w.steps Y₀.page := by
  have h := w.layout.before e.mask a
  have z : lane ∉ D := fun u => lt_irrefl _ ((a _).mp u)
  have b := enter_time h g (e.late _ z) d
  have c := change_page (z₀:=Y₀.page) (t:=t) (steps:=w.steps) lane
    (keys (w.enter lane P S Y₀.live (Y₀.page lane)).value)
  simp only [visit,append_eq,visitFee,mul_assoc,add_mul] at b ⊢
  scalar_charges

theorem all_lanes (e : w.Visited P S R ∅ Y₀) (g : w.Price t δ r) (d : w.Good P S R) :
    let z := stride (w.visit P S) (List.finRange ℓ) Y₀
    w.Visited P S R univ z.value ∧
      z.cost*(w.table.group*n) + total t w.steps z.value.page ≤
      (visitFee t w.steps w.table.group n N + 24*(w.table.group*n))*ℓ +
        5*(w.table.group*n) + total t w.steps Y₀.page := by
  have u := walk_complete (inv:=w.Visited P S R) (φ:=fun y => total t w.steps y.page)
    (step:=w.visit P S) (m:=w.table.group*n) (k:=visitFee t w.steps w.table.group n N)
    (fun i _ _ a v => ⟨v.next g d a,v.bill g d a⟩) _ (increasing ℓ)
    (by rw [positions,empty_union]) (by simp) _ e
  rw [List.length_finRange] at u
  exact u

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
