import GMP.Panels.Decoder.Request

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


def projection (q : Requests) : Run (Requests × ℕ × ℕ) :=
  Cost.bind (Cost.size q.2.2) fun p =>
  Cost.bind (Cost.mul 2 p) fun d =>
  Cost.bind (fill request 0 (d,q)) fun z =>
  frame Odd.pair (z.1,z.1.2.1.1.2.1,z.2)

theorem projection_checked : Checked Bit projection := by
  certify_cost [request_checked,Odd.pair_checked]

theorem projection_bound (c p w : ℕ) :
    1+(1+(3+2*(2*p)*(23+c*(1+w)+7)+(12+37*(2*(2*p))+w*(42+2*(2*p)*36))+1)+1)+1 ≤
      (500+4*c)*(p+1)*(w+1) := by
  ring_nf
  omega

namespace Schedule

variable {E : Schedule p (Q ∩ h.pairs i)} {c : ℕ}

theorem projection_spec (sel : Encodes X (Fin.val ∘ E.id))
    (β : Small.Bits (E.restrict (h.beta i Q)) Y) (ok : Trail.Valid h L)
    (hi : h.family.keep k i) (price : ProjectBound c) :
    let d : Requests := ((h.CutId i,h.target i Q),(L,X),Y)
    let z := projection d
    z.1.1 = d ∧
      (∀ v, Trail.unitOf z.1.2.1 v + Trail.unitOf z.1.2.2 v = h.lifted i Q v) ∧
      z.2 ≤ (500+4*c)*(p+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨back,data,tm⟩ := requests_spec sel β price L
  have fit (j) := E.capacity ok hi j
  have room : Tree.capacity n m ≤ 2^Time.width (Tree.capacity n m) :=
    (show Tree.capacity n m ≤ 2*Tree.capacity n m by omega).trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨out,limit⟩ := Odd.pair_spec data (fun j => (fit j).trans_le room)
  simp only [projection,Cost.bind,Cost.size,β.1,Cost.mul,frame,back,ok.amount]
  refine ⟨trivial,Odd.top_value (E.keys_value ok hi) fit (h.two_units ok.lineage hi Q) out,?_⟩
  rw [ok.amount] at tm
  apply le_trans _ (projection_bound _ _ _)
  omega

end Schedule

end GMP.Panels.Decoder

