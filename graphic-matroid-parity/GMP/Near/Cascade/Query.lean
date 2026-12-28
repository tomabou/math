import GMP.Near.Cascade.Locations

/-!
# Fractional cascading for one query

All second-coordinate books are prepared with a number of scalar
steps linear in the height of the first-coordinate tree.
-/

namespace GMP.Near.Cascade.Trace

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Start := Request → Run (Array ℕ)
abbrev Continue := Tape → Run (Array ℕ)

def pipeline (p : Start) (q r : Continue) := Fixed.pass (Fixed.pass p q) r

def query (F : Type) [Field F] [DecidableEq F] (k : ℕ) :=
  pipeline (roots F k) (transfers F k) (locations F k)

theorem checkedQuery {F : Type} [Field F] [DecidableEq F] (k : ℕ) :
    Checked F (fun x => keep x (query F k x)) :=
  checkedPass (checkedPass (checkedRoots k) (checkedTransfers k)) (checkedLocations k)

theorem pipeline_spec {k : ℕ} {p : Start} {q r : Continue}
    (initial : ∃ C : ℕ, ∀ R K g, Ready k R K g →
      Roots k g (p g).1 ∧ (p g).2 ≤ C*(g.z.x.H+1))
    (second : ∃ C : ℕ, ∀ R K g a, Ready k R K g → Roots k g a →
      Done k g (q (g,a)).1 ∧ (q (g,a)).2 ≤ C*(g.z.x.H+1))
    (last : ∃ C : ℕ, ∀ R K g w, Ready k R K g → Done k g w →
      Located k g (r (g,w)).1 ∧ (r (g,w)).2 ≤ C*(g.z.x.H+1)) :
    ∃ C : ℕ, ∀ R K g, Ready k R K g →
      let y := pipeline p q r g
      Located k g y.1 ∧ y.2 ≤ C*(g.z.x.H+1) := by
  obtain ⟨A,root⟩ := initial
  obtain ⟨B,move⟩ := second
  obtain ⟨C,value⟩ := last
  refine ⟨A+B+C+2,?_⟩
  intro R K g h
  obtain ⟨a,i⟩ := root _ _ _ h
  obtain ⟨b,j⟩ := move _ _ _ _ h a
  obtain ⟨c,l⟩ := value _ _ _ _ h b
  simp only [pipeline,Fixed.pass,Cost.bind,Nat.add_mul]
  exact ⟨c,by omega⟩

theorem query_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ R K g, Ready k R K g →
      let y := query F k g
      Located k g y.1 ∧ y.2 ≤ C*(g.z.x.H+1) :=
  pipeline_spec (p := roots F k) (q := transfers F k) (r := locations F k)
    (roots_spec F k) (transfers_spec F k) (locations_spec F k)

end GMP.Near.Cascade.Trace
