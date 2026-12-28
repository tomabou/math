import GMP.Panels.Decoder.Coordinate

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p (Q ∩ h.pairs i))


variable (showing : Tour.Realizes G (Refresh.onTree s h.roots) rot rank)
    (B : (E.stroke showing).Pins)

theorem answer (line : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (nz : h.weight i Q x ≠ 0) (free : ¬h.isTip x) :
    B.fragment.Answer (E.restrict (h.edgeBit i)) (E.restrict (h.beta i Q)) := by
  obtain ⟨c,d⟩ := h.decode_exists line hi Q
  obtain ⟨sol,orth⟩ := (E.decoded showing B d.supported).mp d
  exact ⟨⟨c,sol⟩,E.restrict_ne d.supported (h.beta_ne hi nz free),orth⟩

theorem unicity (line : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (nz : h.weight i Q x ≠ 0) {v : Fin (2*p) → Bit}
    (out : B.fragment.Answer (E.restrict (h.edgeBit i)) v) :
    v = E.restrict (h.beta i Q) := by
  obtain ⟨c,sol⟩ := out.valid
  have decoded : h.Decoded i Q (E.pad v) c := by
    apply (E.decoded showing B (E.pad_within v)).mpr
    rw [E.restrict_pad]
    exact ⟨sol,out.orthogonal⟩
  rw [← h.beta_unique line hi nz decoded (E.pad_ne out.nonzero),E.restrict_pad]

theorem compute {flags : Array Bool} {I : Small.Edges} {marks : Array Bit}
    (tree : Encodes flags (E.tree s)) (r : RanksOf (E.stroke showing) I)
    (f : Small.Bits (E.restrict (h.edgeBit i)) marks)
    (line : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (nz : h.weight i Q x ≠ 0) (free : ¬h.isTip x) :
    let z := Decoder.solve (((Time.width (Tree.capacity n m),2*p),flags,I),marks)
    Small.Bits (E.restrict (h.beta i Q)) z.1 ∧ z.2 ≤ cost (2*p) (Time.width (Tree.capacity n m)) := by
  obtain ⟨⟨B,v,out,ans⟩,lim⟩ := solve_spec (S:=E.stroke showing) tree r
    (E.fit showing) f (fun B => E.answer showing B line hi nz free)
  rw [E.unicity showing B line hi nz ans] at out
  exact ⟨out,lim⟩

end Schedule

end GMP.Panels.Decoder

