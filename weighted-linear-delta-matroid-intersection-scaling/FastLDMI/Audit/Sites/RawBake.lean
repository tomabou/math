import FastLDMI.Audit.Sites.RawSources

/-!
Replacing the source table by writes over arbitrary prior contents
preserves the entire package of evaluation and recovery closures and
the exact construction cost. The proof compares feeds only on the
actual generated source indices.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [Fintype V] [DecidableEq K] {N : List (Bundle V K)} {C : V → V → K}
    {x : V} {xs l : List V} {D : Finset V} {u : V → V} {y : Many.Extended.Reply V K}
    {A Z : Measured (PanelData V K (x::l) n)}

theorem BakeRows.congr (q : BakeRows xs D u x l A y m)
    (t : A.time = Z.time) (p : A.result.source = Z.result.source)
    (e : A.result.entries = Z.result.entries)
    (b : A.result.tab.transit = Z.result.tab.transit)
    (v : A.result.tab.tags = Z.result.tab.tags)
    (w : A.result.tab.allowed = Z.result.tab.allowed)
    (f : ∀ i, A.result.tab.sources (A.result.source i) = Z.result.tab.sources (A.result.source i)) :
    BakeRows xs D u x l Z y m := by
  cases q with
  | run g =>
    have r := generate_congr f g
    rw [p,b,v,w] at r
    rw [reply_congr f,p,e,b,t]
    exact .run r

theorem rawBake_iff (n : ℕ) (old : V → Fin n → K) :
    BakeRows xs D u x l (rawPanel n old B s D u x l C N) y m ↔
      BakeRows xs D u x l (panelRows B s D u x l C N n) y m := by
  obtain ⟨t,p,f⟩ := rawPanel_exact n old B s D u x l C N
  refine ⟨fun q => q.congr t p rfl rfl rfl rfl f, fun q =>
    q.congr t.symm p.symm rfl rfl rfl rfl ?_⟩
  intro i
  rw [← p]
  exact (f _).symm

end FastLDMI.Audit.Sites
