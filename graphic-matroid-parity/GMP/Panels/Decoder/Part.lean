import GMP.Panels.Decoder.Materials

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

open GMP.Cost GMP.Structures.Generation


namespace Schedule

variable {E : Schedule p (Q ∩ h.pairs i)} {c : ℕ}
    (sel : Encodes X (Fin.val ∘ E.id)) (ok : Trail.Valid h L)
    (basis : Tree.Chart G s rows)
    (showing : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt points))
    (hi : h.family.keep k i) (price : OutsideBound c)

include sel ok basis showing hi price

theorem realPart_spec (nz : h.weight i Q x ≠ 0) (free : ¬h.isTip x) :
    let d : Data := ((rows,points),L,X)
    let z := realPart ((n,h.CutId i),d)
    z.1.1 = d ∧ Small.Bits (E.restrict (h.beta i Q)) z.1.2 ∧
      z.2 ≤ (50000+2*c)*(p+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨⟨flags,I,marks,back,tree,ch,f⟩,tm⟩ := gather_spec sel ok basis showing hi price
  obtain ⟨out,cost⟩ := E.compute showing tree ch f ok.lineage hi nz free
  have lim : 2*p+1 ≤ Tree.capacity n m := by have := E.size; unfold Tree.capacity; omega
  simp only [realPart,Cost.bind,frame,back]
  refine ⟨trivial,out,?_⟩
  exact (Nat.add_le_add (Nat.add_le_add tm cost) le_rfl).trans (real_bound (Time.width_mono lim))

end Schedule

end GMP.Panels.Decoder

