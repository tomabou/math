import GMP.Panels.FutureRegular

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


namespace Bag

open scoped symmDiff
variable {h} (B : h.Bag) {ε : Bool}

theorem extend {T : UMP.Selection m} (hs : Lower G.matrix s (2*k+1))
    (next : Tight G.matrix (s ∆ B.proposal) T j (2*k+1)) :
    ∃ D, B.Forecast D (s ∆ T) ∧ (D \ B.spent).card = 2*j := by
  obtain ⟨X,e⟩ := B.exchange.extend hs next
  have larger := e.larger
  have keep := e.support
  rw [symmDiff_symmDiff_cancel_left] at keep
  have retired : B.spent ⊆ h.roots \ X := by
    intro z hz
    exact mem_sdiff.mpr ⟨B.sub hz,fun hx => (mem_sdiff.mp (e.stock hx)).2 hz⟩
  have reg := larger.regular
  have eq : h.roots \ (h.roots \ X) = X := Finset.sdiff_sdiff_eq_self larger.subset
  have pivot : UMP.Dictionary.PivotOK h.initial (s ∆ (s ∆ T)) (h.roots \ (h.roots \ X)) := by
    rw [eq,symmDiff_symmDiff_cancel_left]
    exact reg
  have dist := larger.tight.dist
  rw [UMP.distance_card] at dist
  refine ⟨_,⟨sdiff_subset,retired,keep,
    Shell.reach h.root_contract _ sdiff_subset larger.release dist rfl pivot⟩,?_⟩
  rw [card_sdiff_of_subset retired,B.cost,larger.release]
  omega

theorem blocked (hs : Lower G.matrix s (2*k+1)) (stop : Sheet.Exhausted B ε)
    {T : UMP.Selection m} (next : Tight G.matrix (s ∆ B.proposal) T j (2*k+1)) :
    j ≤ (B.closed ε).card := by
  obtain ⟨D,f,amount⟩ := B.extend hs next
  have := FrozenChart.Forecast.bound f stop
  omega

theorem restart (hs : Lower G.matrix s (2*k+1)) (closed : B.Bounded ε)
    (stop : Sheet.Exhausted B ε) {T : UMP.Selection m}
    (next : Tight G.matrix (s ∆ B.proposal) T j (2*k+1)) :
    j ≤ if ε then B.days else B.days*(2*k+1) :=
  (B.blocked hs stop next).trans closed

end Bag
end GMP.Panels.FrozenChart
