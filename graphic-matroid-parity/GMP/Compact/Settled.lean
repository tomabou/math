import GMP.Compact.Selection

/-! # Transferring a stopping certificate from the reduced input -/

namespace GMP.Compact

open Execution Reduction.ArrayCode

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def innerBody (p : GraphicCode) : Body :=
  fun x => erase ((Shortcut.compile (Shortcut.tests L) p).eval x)

private theorem finished {u v : ℕ} (H : Instance (Fin u) (Fin v))
    (fs : List Shortcut.Check) (p : GraphicCode) (z : Log Shortcut.Outcome)
    (ok : Shortcut.Result H fs z.1) (hit : ∃ a, z.1 = .inl a) :
    Correct H (erase (Shortcut.finish p z)) ∧
    (erase (Shortcut.finish p z)).2 = z.2.length := by
  rcases z with ⟨a | x,es⟩
  · exact ⟨ok,rfl⟩
  obtain ⟨_,no⟩ := hit
  contradiction

theorem solution (p : GraphicCode) (ok : Ready L G) (pos : 0 < G.retained.card) :
    Correct G.pack.reduced (innerBody L p (GMP.encode G.pack.reduced)) ∧
      (innerBody L p (GMP.encode G.pack.reduced)).2 = (innerLog L G).2.length := by
  rw [innerBody,Shortcut.execution]
  exact finished G.pack.reduced (Shortcut.tests L) p (innerLog L G)
    (Shortcut.result G.pack.reduced (Shortcut.tests_ok L)) (ok pos)

theorem ready_cost (p : GraphicCode) (ok : Ready L G) :
    term G (innerBody L p) = insideCost L G := by
  unfold term insideCost
  split
  · rfl
  next h => exact (solution L G p ok (Nat.pos_of_ne_zero h)).2

theorem solved (p : GraphicCode) (ok : Ready L G) :
    let z := outer (innerBody L p) (GMP.encode G)
    Correct G z ∧ z.2 ≤ 131+65*n+636*m+insideCost L G := by
  have h := measured G (innerBody L p) (fun u => (solution L G p ok u).1)
  rw [ready_cost L G p ok] at h
  exact h

end GMP.Compact
