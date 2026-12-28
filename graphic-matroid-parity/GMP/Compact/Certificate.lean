import GMP.Compact.Return
import GMP.Compact.Global
import GMP.Stable.Price

/-!
# A full observable execution after discarding arbitrary multiplicities

The dimension bound is on the number of retained pair types. The
preprocessing and restoration charges concern every original label.
A successful observation gives the full run for every continuation.
-/

namespace GMP.Compact

open Execution

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

/-- The closed form counts the output bits at the original dimensions. -/
def outside (q : ℕ) :=
  if G.retained.card = 0 then 120+59*n+517*m
  else 131+59*n+517*m+116*G.retained.card+6*G.active.card+3*q

theorem prices (p : GraphicCode) (ok : Ready L G) :
    let r := outer (innerBody L p) (GMP.encode G)
    r.2 = outside G (GMP.decode m r.1).card + insideCost L G := by
  have a := exact_outer G (innerBody L p) (fun h => (solution L G p ok h).1.1)
  rw [ready_cost L G p ok] at a
  exact a

def Certificate (x : GMP.Input) (z : Log Shortcut.Answer) : Prop :=
  probe L x = (.inl z.1,z.2) ∧
  z.1.size = m ∧ G.Maximum (GMP.decode m z.1) ∧
  z.2.length = outside G (GMP.decode m z.1).card + insideCost L G ∧
  z.2.length ≤ 131+65*n+636*m+Shortcut.limit L G.active.card G.retained.card ∧
  ∀ p : GraphicCode, (algorithm L p).Executes x z

theorem certificate {z : Log Shortcut.Answer}
    (yes : probe L (GMP.encode G) = (.inl z.1,z.2)) : Certificate L G (GMP.encode G) z := by
  have ok := ready L G (a:=z.1) (congrArg Prod.fst yes)
  let p : GraphicCode := .input .fst (.alloc .bit .arg (.lit .bit false))
  have eq := (Code.executes_iff ..).mp (hit yes p)
  have status := solved L G p ok
  have cost := prices L G p ok
  have e := erased L p (GMP.encode G)
  rw [eq] at e
  rw [← e] at status cost
  exact ⟨yes,status.1.1,status.1.2,cost,
    status.2.trans (Nat.add_le_add_left (insideCost_le L G) _),hit yes⟩

theorem complete {a : Array ℕ} (h : Endpoints.Valid n m a)
    (short : (Endpoints.graph h).retained.card ≤ L) :
    ∃! z : Log Shortcut.Answer, Certificate L (Endpoints.graph h) (n,a) z := by
  obtain ⟨z,yes⟩ := returns L (Endpoints.graph h) (ready_small L _ short)
  have cert := certificate L (Endpoints.graph h) yes
  rw [Endpoints.roundtrip h] at cert
  refine ⟨z,cert,?_⟩
  intro y hy
  have eq : ((.inl y.1 : Result),y.2) = (.inl z.1,z.2) := hy.1.symm.trans cert.1
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

end GMP.Compact
