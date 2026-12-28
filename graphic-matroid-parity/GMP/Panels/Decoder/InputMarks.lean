import GMP.Panels.Decoder.InputRows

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


abbrev Family := ℕ × Trail.Library × Array ℕ

def outsideAt (q : Family × ℕ) :=
  Cost.bind (rawAt (q.1.2.2,q.2)) fun e =>
  let z := frame Trail.outside ((q.1.1,q.1.2.2),q.1.2.1,e,q.1.1)
  (((z.1.1.1,z.1.2.1,z.1.1.2),z.1.2.2),z.2)

theorem outsideAt_checked : Checked Bit (fill outsideAt 0) := by
  exact fill_checked .field (by certify_cost [rawAt_expr,Trail.outside_checked]) _

def OutsideBound (c : ℕ) := ∀ L i j, (Trail.outside (L,i,j)).2 ≤ c*(1+L.2.1)

namespace Schedule

variable {E : Schedule p (Q ∩ h.pairs i)} (sel : Encodes X (Fin.val ∘ E.id)) {c : ℕ}

include sel

theorem outside_spec (hi : h.family.keep k i) (ok : Trail.Valid h L) (price : OutsideBound c) :
    let z := fill outsideAt 0 (2*p,h.CutId i,L,X)
    z.1.1 = (h.CutId i,L,X) ∧ Small.Bits (E.restrict (h.edgeBit i)) z.1.2 ∧
      z.2 ≤ 3+2*p*(12+c*(1+L.2.1)+7) := by
  apply indexed (k:=12+c*(1+L.2.1))
  intro j
  have live : (config G.matrix s).real (E.node n j) = true := rfl
  have lim := price L (num (E.node n j)) (h.CutId i)
  simp only [outsideAt,raw sel n j,Cost.bind,frame,ok.outside_value live hi]
  exact ⟨rfl,by omega⟩

theorem basis_spec (basis : Tree.Chart G s rows) :
    let z := fill basisAt false (2*p,rows,X)
    z.1.1 = (rows,X) ∧ Encodes z.1.2 (E.tree s) ∧ z.2 ≤ 3+2*p*21 := by
  apply indexed (k:=14)
  intro j
  rw [basisAt_spec sel basis j]
  exact ⟨rfl,le_rfl⟩

theorem ranks_spec (showing : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt points)) :
    let z := fill ranksAt (0,0) (2*p,(n,points),X)
    z.1.1 = ((n,points),X) ∧ RanksOf (E.stroke showing) z.1.2 ∧ z.2 ≤ 3+2*p*31 := by
  apply indexed (k:=24)
  intro j
  rw [ranksAt_spec (points:=points) sel n j]
  exact ⟨rfl,le_rfl⟩

end Schedule

end GMP.Panels.Decoder
