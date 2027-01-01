import FastLDMI.Execution.Control.Products
import FastLDMI.Blocking.Pipe.Tree.ScaleBounds

/-! A record of all power calls made for a list of widths. A common bound on the exponents controls the whole sequence, regardless of the branches that selected it. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

def series (x : ℕ) (ds : List ℕ) : Sheet :=
  ds.flatMap (fun d => (powerRun x d).record)

theorem series_cons (x d : ℕ) (ds : List ℕ) :
    series x (d::ds) = (powerRun x d).record ++ series x ds := rfl

theorem series_nil (x : ℕ) : series x [] = [] := rfl

theorem series_within (q : 0 < x) (m : D ≤ b) (v : x^D ≤ b)
    {ds : List ℕ} (h : ∀ d ∈ ds, d ≤ D) : Within b (series x ds) := by
  induction ds with
  | nil => simp [series_nil,Within]
  | cons d ds ih =>
    rw [series_cons,within_join]
    exact ⟨power_within q le_rfl (h d (List.mem_cons_self ..)) m v,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem series_cost (x : ℕ) (ds : List ℕ) :
    (series x ds).length = (ds.map (fun d => (Bank.repeated x d).cost)).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [series_cons,List.length_append,(power_agrees _ _).2,ih,List.map_cons,List.sum_cons]

end FastLDMI.Steps.Arithmetic
