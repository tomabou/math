import GMP.Near.Prefix.Ordinary

/-!
# Ordinary terminal lists and union search

The two-cursor invariant replaces explicit concatenations. An
entry passed by the right cursor may later be inspected once by
the left cursor. Consequently the initial allowance is twice
the number of references at each layer, with no per-merge cost.

The routines `mount`, `Union.install`, and `Union.search` have
corresponding syntax certificates and bounds. The constants in
`ordinary_query` are fixed by those programs, independently of
array lengths, row assignments, and the sequence of queries.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit

variable {E : Type}

theorem checkedOrdinary (p : Palette E) (a : Reader E) (l : Locator (Ordinary E)) :
    Checked Bit (fun v : Union.Job (Ordinary E) =>
      Reduction.ArrayCode.keep v.1 (Union.search (service p a l) v)) :=
  Union.checkedSearch _

theorem ordinary_query (p : Palette E) (a : Reader E) (l : Locator (Ordinary E)) :
    ∃ A B C, ∀ (W : World E) d r f (U : Union.World (Ordinary E)),
      Singles a W → Colors p W U.references U.key → Points (W.layer d A) r →
      Fits (W.ordinary d r f A B) U l →
      ∀ c, U.Legal c → ∀ s, Union.ReadyAt U s →
        let z := Union.search (service p a l) ((U.g,c),s)
        Union.ReadyAt U z.1.1 ∧ U.Answer c z.1.2 ∧
          z.2+Union.funds U C z.1.1 ≤ Union.funds U C s + Union.allowance U C z.1.2 := by
  obtain ⟨A,B,C,laws⟩ := service_bound p a l
  obtain ⟨H,bound⟩ := Union.search_bound (service p a l)
  refine ⟨A,B,H+C+23,?_⟩
  intro W d r f U single colors links fit c legal s ok
  exact Union.search_spec bound (laws W d r f U single colors links fit) legal ok

end GMP.Near.Prefix
