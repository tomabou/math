import FastLDMI.Audit.HalfAudit.Build

/-! # Exact locality of the tournament, including the paid tests -/

open Finset
open LDMI hiding join
namespace FastLDMI.HalfAudit
open Gliding.Tourney
open MM (Result)
variable {V : Type} {G : V → V → Prop} {x y : Heap V} {g g' : V → V → Result ℤ}
  {t t' : V × V → Result Bool} {r : V × V}


theorem agree_discover (e : Agree G g' g)
    (v : ∀ z : V × V, G z.1 z.2 → t' z = t z)
    (u : ℤ) (k : ℕ) (p : Enclosed G x) :
    discover g' t' u k x = discover g t u k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [discover,discover]
    cases h : peek x with
    | none => rfl
    | some r =>
      have a := p.top r h
      have b := e _ _ a
      have c := v r a
      obtain ⟨d,o⟩ := agree_pop e p
      simp only [b,c,d,ih o]

variable [DecidableEq V] [Fintype V] {F L : Finset V} {p p' : V → Result Bool}

/-- Agreement on the selected rows, columns and nonnegative sums is
enough. Both the return value and the exact accumulated cost agree,
without monotonicity or cost hypotheses on the alternative procedures. -/
theorem search_local (d : Axis V) (q : V → ℤ)
    (u : Chooses p F) (v : Chooses p' L)
    (e : ∀ i j, (i,j) ∈ grid q F L → g' i j = g i j)
    (test : ∀ z ∈ grid q F L, t' z = t z) (cap : ℤ) :
    search d p p' q g' t' cap = search d p p' q g t cap := by
  obtain ⟨f,o⟩ := agree_plant d q u v e
  have r := agree_discover (g':=g') (g:=g) (G:=fun i j => (i,j) ∈ grid q F L)
    e test cap (d.len*d.len) o
  simp only [search,f,r]

end FastLDMI.HalfAudit
