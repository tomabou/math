import FastLDMI.Window.Arrival
import FastLDMI.Window.Gravity

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {n : ℕ}
  (p : R.Ready D)

/-!
# Transport of the scan cutoff to a retained or heavy child

Only the old maximum, its parent, the representative table and one
fresh probe at the released hub are needed to obtain the new answer.
-/

def update (d : V → ℕ) (H : Finset V) (h : V)
    (r : V → V) (u : Option (V × Option V)) (o : Option (Option V)) :=
  correct d h (carry (rep r) (select H u)) o

theorem Ready.updated (p : R.Ready D) {m k₀ : ℕ} {c : V → ℕ} {r : V → V}
    {d : V → ℕ} {H : Finset V} {f : V → K}
    {x : Option (V × Option V)} {o : Option (Option V)}
    (z : R.Stage s n c r) (w : k₀ ≤ n) (cut : Cut s c k₀ m)
    (old : Gold R.rank k₀ (R.past D) P d x)
    (h : suffix d P H) (t : Priority d H i f)
    (e : ∀ y ∈ H, R.Meter D s m y i (f y))
    (g : Probe s.rank m (now s D) i H o) :
    Gold s.rank m (now s D) H d (update d H i r x o) := by
  have q (y : V) (k : y ∈ H) :
      Transport s.rank m (R.image s) (R.past D y) (subtract (now s D) i f y) :=
    (e _ k).transport p.alt
  exact Gold.correct_ok t ((old.select_ok h).carry_ok (p.rise z w cut) q) g

end Roster

end
end FastLDMI.Gliding
