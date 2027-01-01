import FastLDMI.Blocking.Pipe.Scalar.VisitTime

/-! A full deterministic liveness refresh returns both the exact reachable mask and tight predecessor cursors for all ordinary columns. -/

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

def recompute (w : Screen n ℓ N V W K) (P S : Finset (Fin N))
    (b : Pages n ℓ) : Result (State n ℓ N) :=
  let q := emptyBits N
  let y := clone b
  let v := Activation.lane ℓ true
  let z := stride (w.visit P S) v.value ⟨q.value,y.value⟩
  ⟨z.value,2*callWith 1+q.cost+y.cost+callWith 2+v.cost+produce 2+
    callWith 3+z.cost+produce 1⟩

def Cover (w : Screen n ℓ N V W K) (P S R : Finset (Fin N)) (b : Pages n ℓ) :=
  ∀ j, w.Ready P S R j (b j)

def Exact (w : Screen n ℓ N V W K) (P S R : Finset (Fin N)) (b : Pages n ℓ) :=
  ∀ j, w.Resolved P S R j (b j)

theorem Cover.begin (e : w.Cover P S R z₀) : w.Visited P S R ∅ ⟨∅,z₀⟩ := by
  constructor
  · simp [Layout.Accepted]
  · simp
  · exact fun j _ => e j

theorem recompute_ok (e : w.Cover P S R z₀) (g : w.Price t δ r)
    (d : w.Good P S R) :
    (w.recompute P S z₀).value.live = R ∧
    w.Exact P S R (w.recompute P S z₀).value.page := by
  have h : w.Visited P S R univ (w.recompute P S z₀).value := by
    simp only [recompute,emptyBits_eq,clone_eq]
    exact (all_lanes e.begin g d).1
  refine ⟨?_,fun j => h.early _ (mem_univ _)⟩
  ext i
  simpa only [mem_univ,and_true] using h.mask i

theorem recompute_raw (e : w.Cover P S R z₀) (g : w.Price t δ r)
    (d : w.Good P S R) :
    (w.recompute P S z₀).cost*(w.table.group*n) +
      total t w.steps (w.recompute P S z₀).value.page ≤
    (visitFee t w.steps w.table.group n N + 24*(w.table.group*n))*ℓ +
      (60+N*4+ℓ*4+ℓ*5)*(w.table.group*n) + total t w.steps z₀ := by
  have h := (all_lanes e.begin g d).2
  simp only [recompute,emptyBits_eq,clone_eq,lane_time,add_mul] at h ⊢
  simp only [Activation.lane,if_true]
  scalar_charges

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
