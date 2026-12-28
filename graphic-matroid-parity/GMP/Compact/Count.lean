import GMP.Compact.Global
import GMP.Shortcut.Formula
import GMP.Stable.Price

/-!
# Charge of the attempted tests on the reduced graph

For a conclusive observation the sum on the right uses only counts
of vertices, pairs, accepted offers and traversed parent links.
Without a hit the cost of the continuation has to be added.
-/

namespace GMP.Compact

open Execution

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

theorem probe_length :
    (Shortcut.probe (Shortcut.tests L) (GMP.encode G)).2.length =
      (Shortcut.formula L m (GMP.encode G)).sum := by
  rw [← Shortcut.formula_eq,← Shortcut.inspect_spec]
  simp only [Shortcut.Readout.total,Shortcut.charges,List.length_flatten]

def attempted :=
  if G.retained.card = 0 then 0 else
    (Shortcut.formula L G.retained.card (GMP.encode G.pack.reduced)).sum

theorem attempted_eq : insideCost L G = attempted L G := by
  unfold insideCost attempted
  split
  · rfl
  exact probe_length L G.pack.reduced

def carried (p : GraphicCode) :=
  if G.retained.card = 0 then 0 else
    Shortcut.later p (GMP.encode G.pack.reduced)
      (Shortcut.inspect (Shortcut.tests L) (GMP.encode G.pack.reduced)).answer

private theorem paid (p : GraphicCode) :
    (innerBody L p (GMP.encode G)).2 =
      (Shortcut.formula L m (GMP.encode G)).sum +
      Shortcut.later p (GMP.encode G) (Shortcut.inspect (Shortcut.tests L) (GMP.encode G)).answer :=
  Shortcut.evaluated G L p _ ((Code.executes_iff ..).mpr rfl)

theorem callee (p : GraphicCode) :
    term G (innerBody L p) = attempted L G + carried L G p := by
  unfold term attempted carried
  split
  · rfl
  exact paid L G.pack.reduced p

theorem no_extra (p : GraphicCode) (ok : Ready L G) : carried L G p = 0 := by
  have e := callee L G p
  rw [ready_cost L G p ok,attempted_eq] at e
  exact (Nat.add_left_cancel ((Nat.add_zero _).trans e)).symm

end GMP.Compact
