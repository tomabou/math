import FastLDMI.Blocking.Pipe.Tier.LitePageLoad

/-! A screened handle shares every unaffected page. Copy only the directory of page pointers and rebuild exactly the addressed page. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

namespace Row
variable {s : Domain I}

def clear (o : Arms.Dag.Order I) (s : Domain I) (n : ℕ) (U : Finset I)
    (r : Row I K) : Result (Row I K) :=
  let x := erase U (r.pages n).data
  let p := Page.load (entries o (s.tile n)) x
  let copy := s.levels*(test1+fetch1+store1+arith1+pass1)
  let filterCost := (s.tile n).card*(readNode 2+fetch1+test1+fetch1+store1+pass1)
  ⟨{r with pages := Function.update r.pages n p.value},
    fields 3+copy+callWith 2+filterCost+p.cost+store1+produce 3⟩

theorem masked (U : Finset I) (b : Disjoint U H) (x : I → K) :
    Page.ofRow H x = Page.ofRow H (erase U x) :=
  Page.agree fun _ m => (if_neg (fun n => disjoint_left.mp b n m)).symm

theorem clear_eq (g : s.Valid) (h : U ⊆ s.tile n) (x : I → K) (o : Arms.Dag.Order I) :
    (clear o s n U (ofRow s x)).value = ofRow s (erase U x) := by
  have u : U ⊆ s.ordinary := h.trans inter_subset_right
  have y : erase s.ordinary x = erase s.ordinary (erase U x) := by
    funext i
    by_cases m : i ∈ s.ordinary
    · simp [erase,m]
    have w : i ∉ U := fun p => m (u p)
    simp [erase,m,w]
  have v := congrArg Page.lit (masked U (Disjoint.mono_left u g.separate.symm) x)
  simp only [clear,ofRow,(Page.load_ok ..).1]
  refine congr (congrArg₂ Row.mk y v) ?_
  funext j
  by_cases t : j = n
  · subst j
    rw [Function.update_self]
    apply Page.agree
    intro i m
    simp only [erase,Page.access m]
  rw [Function.update_of_ne t]
  apply masked
  exact disjoint_left.mpr fun _ i e =>
    t ((Domain.tile_band e).symm.trans (Domain.tile_band (h i)))

theorem clear_cost (o : Arms.Dag.Order I) (s : Domain I) (n : ℕ)
    (U : Finset I) (r : Row I K) :
    (clear o s n U r).cost ≤ 60*(s.width+s.levels+1) := by
  have z := load_budget o s n (erase U (r.pages n).data)
  have h := s.small n
  simp only [clear]
  scalar_charges

end Row

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

