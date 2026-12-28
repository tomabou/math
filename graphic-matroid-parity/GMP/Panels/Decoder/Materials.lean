import GMP.Panels.Decoder.Gather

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


def preparation (p w c : ℕ) := 16+2*p*(71+c*(1+w))

namespace Schedule

variable {E : Schedule p (Q ∩ h.pairs i)} {c : ℕ}
    (sel : Encodes X (Fin.val ∘ E.id)) (ok : Trail.Valid h L)
    (basis : Tree.Chart G s rows)
    (showing : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt points))
    (hi : h.family.keep k i) (price : OutsideBound c)

include sel ok basis showing hi price

theorem gather_spec :
    let d : Data := ((rows,points),L,X)
    let z := gather ((n,h.CutId i),d)
    (∃ flags ranks marks,
      z.1 = (d,((Time.width (Tree.capacity n m),2*p),flags,ranks),marks) ∧
        Encodes flags (E.tree s) ∧ RanksOf (E.stroke showing) ranks ∧
        Small.Bits (E.restrict (h.edgeBit i)) marks) ∧
      z.2 ≤ preparation p (Time.width (Tree.capacity n m)) c := by
  obtain ⟨b,tree,tb⟩ := basis_spec sel basis
  obtain ⟨r,ch,tr⟩ := ranks_spec sel showing
  obtain ⟨o,f,toc⟩ := outside_spec sel hi ok price
  simp only [gather,Cost.bind,Cost.size,Cost.mul,frame,sel.1,b,r,o,ok.amount]
  refine ⟨⟨_,_,_,rfl,tree,ch,f⟩,?_⟩
  rw [ok.amount] at toc
  unfold preparation
  ring_nf at tb tr toc ⊢
  omega

end Schedule

theorem real_bound {p w c : ℕ} (le : Time.width (2*p+1) ≤ w) :
    preparation p w c + cost (2*p) w + 1 ≤ (50000+2*c)*(p+1)*(w+1) := by
  have h := Nat.mul_le_mul_left p le
  unfold preparation cost
  ring_nf at h le ⊢
  omega

end GMP.Panels.Decoder

