import GMP.Panels.FrozenGrid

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

namespace Exact

variable {h} (d : h.Exact D Q)
include d

theorem grid_terms (sparse : h.Spread W)
    (piece : Pf.Piece t (h.support D Q).vertices W) (on : OnSupport t W M) :
    OnSupport h.grid W M := by
  obtain ⟨N,n,sub,_⟩ := piece.lift on
  refine ⟨on.1,?_⟩
  intro e me
  obtain ⟨edge,l,r⟩ := on.2 _ me
  refine ⟨h.listed_grid.mpr ⟨?_,?_,edge⟩,l,r⟩
  all_goals
    have adj : Adj t.A e.1 e.2 := .inl edge
    have ne : e.1 ≠ e.2 := fun eq => (history_core _ h.ok).bi.flip adj (congrArg _ eq)
    have apart : ∀ i, h.Outer i → e.1 ∈ h.members i → e.2 ∉ h.members i :=
      fun i hi u v => ne (sparse.sparse i hi _ l u _ r v)
    have zero := (d.tight n).1 e (sub me)
    rw [Chart.slack,h.price_level,h.price_level,h.separate_deadline apart] at zero
    have eq : h.level e.1 + h.level e.2 = 2*k+1 := by omega
  · exact eq
  · exact h.opposite_block adj eq apart
      (fun i hi => sparse.high i hi _ l) (fun i hi => sparse.high i hi _ r)

theorem grid_value (sparse : h.Spread W)
    (piece : Pf.Piece t (h.support D Q).vertices W) : Pf.value h.grid W = Pf.value t W := by
  have eq : Pf.terms h.grid W = Pf.terms t W := by
    ext N
    rw [Pf.mem_terms,Pf.mem_terms]
    refine ⟨fun on => ⟨on.1,?_⟩, d.grid_terms sparse piece⟩
    intro e me
    obtain ⟨a,b⟩ := on.2 _ me
    exact ⟨(h.listed_grid.mp a).2.2,b⟩
  rw [Pf.value,Pf.value,eq]

theorem contracted {I : Type} [DecidableEq I] [Fintype I] {C : Matrix I (Node n m) Bit}
    {F : I → Finset (Node n m)} {S : Finset I}
    (b : Pf.Bundle t (h.activeSpace D Q) C F S)
    (apart : ∀ f : I → Node n m, (∀ i, C i (f i) ≠ 0) → h.Spread (univ.image f)) :
    (Pf.pull h.grid C).det = Pf.value t (h.support D Q).vertices := by
  rw [d.active_value]
  apply b.agree h.grid h.grid_bi
  intro f _ live p
  exact d.grid_value (apart f live) ((h.active_piece D Q).trans p)

end Exact
end GMP.Panels.FrozenChart
