import GMP
import Tests.ContactSum

/-!
# The squared-length estimate on the deployed driver

Only committed gains are counted in the two weighted sums. A visit
with no gain contributes zero to these sums and may still take time.
The measured ledger retains its full cost.
-/

namespace GMP.ContactSum

open Finset Driver Panels

/-- The procedures are fixed before the input. The mask, measured
price, full prefix and third-range sums all use the same report from
the driver on the reduced graph. -/
theorem execution :
    ∃ (p : Outer.Backend) (c : ℕ) (C : ℝ), Solves (Capped.solver p) ∧
      ∀ {n m : ℕ}, Search.Schedule.Compact n m → ∀ G : Instance (Fin n) (Fin m),
      let z := (Capped.reduced p).run (GMP.encode G)
      ∃ report : Report m,
      ∃ history : Replay G.matrix (Policy.K n) (Capped.cap n) (Greedy.seed G) report,
      ∃ prices : Capped.Prices history.trace m c (Outer.factor (C+9)),
        z.1 = GMP.mask report.answer ∧ z.2 = Outer.setup G + prices.measured ∧
        let gains := fun i => Restart.total (Log.entries report.events i)
        (∑ i ∈ Icc 1 (Nat.sqrt n), i^2 * gains i) ≤ 2*n*Nat.sqrt n ∧
        (∑ i ∈ Capped.active n, i^2 * gains i) ≤ 2*n*⌊Time.scale n Time.cutoff⌋₊ := by
  obtain ⟨p,c,K,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have impl := Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok
  refine ⟨Shelf.backend p Search.U1.methods,c,Search.U1.cost+K+50,Capped.solves impl,?_⟩
  intro n m size G
  have law := impl.2 n m size.npos size.mpos size.reduced size.finite G
  obtain ⟨report,history,prices,result,cost⟩ := law.tally
  exact ⟨report,history,prices,result,cost,within history.trace (r := Nat.sqrt n) le_rfl,
    third history.trace size.npos⟩

#print axioms execution

end GMP.ContactSum
