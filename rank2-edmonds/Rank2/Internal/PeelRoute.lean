import Rank2.Internal.PeelFollow

/-!
# Degree-two assignment and cycle search

From two arrays of endpoints and a starting position to the entire
forced chain, the equation assigned at each step, the terminal vertex,
and the start index of a primitive cycle. Each entry read, integer
operation, comparison and table update is charged to the execution.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {G : Graph n}

def finish (n : ℕ) : Code (Record n) (Report n) :=
  .pair (.read (.seq .snd .fst) .fst) (.pair .fst (.seq .snd .snd))

theorem finish_ok (g : Gauge K) (G : Graph n) (σ : Map n) (e : Fin n) :
    Cost g (finish n) (state G σ e n) (emit (trail G σ e)) 1 0 := by
  dsimp only [state]
  rw [partial_end,partial_end]
  let s : Record n K :=
    ((destination G σ)^[n] e,recent (destination G σ) e n,(trail G σ e).point,
      (trail G σ e).equation)
  have hf := Cost.fst (B := Vertex n) (D := Both (Table (Fin n) Index)
    (Both (Arrows n) (Arrows n))) (g := g) (y := s.1) (h := 0) trivial s.2
  have hs := Cost.snd (A := Vertex n) (B := Both (Table (Fin n) Index)
    (Both (Arrows n) (Arrows n))) s.1 (y := s.2) (record_low g s).2
  exact (hs.left.read hf).pair (hf.pair hs.right)

def follow (e : Fin n) := (visit e n le_rfl).seq (finish n)

theorem follow_ok (g : Gauge K) (G : Graph n) (σ : Map n) (e : Fin n) :
    Cost g (follow e) (driver G σ) (emit (trail G σ e)) (31*n+2) 0 :=
  ((visit_ok g G σ e le_rfl).seq (finish_ok g G σ e)).weaken (by omega) le_rfl

def route (o e : Fin n) : Code (Network n) (Report n) := .keep (solve o) (follow e)

theorem route_ok (g : Gauge K) (h : G.Possible) (o e : Fin n) :
    Cost g (route o e) (network G) (emit (trail G (answer G o) e)) (2658*n+5) 0 :=
  ((solve_ok g h o).1.keep (follow_ok g G _ e)).weaken (by omega) le_rfl

end Rank2.Peel.Machine
