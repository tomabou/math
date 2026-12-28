import GMP.Panels.Decoder.Projection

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


abbrev Input := ((ℕ × ℕ) × ℕ × ℕ) × Data
abbrev Output := Data × Array Bit × ℕ × ℕ

/-- The first stage solves the sparse bordered equations. The
second stage telescopes the marked paths and extracts the at most
two surviving unit labels. No read-only input is consumed. -/
def run (q : Input) : Run Output :=
  Cost.bind (frame realPart (q.1.2,(q.1.1.1,q.1.2.1),q.2)) fun z =>
  let r := frame projection (z.2.1.1,z.1,z.2.1.2,z.2.2)
  (((r.1.1,r.1.2.1.2.1),r.1.2.1.2.2,r.1.2.2),r.2)

theorem run_checked : Checked Bit run := by
  certify_cost [realPart_checked,projection_checked]

theorem run_spec {c b : ℕ} (outside : OutsideBound c) (project : ProjectBound b)
    (ok : Trail.Valid h L) (basis : Tree.Chart G s rows)
    (display : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt points))
    (hi : h.family.keep k i) (sel : Recorded (Q ∩ h.pairs i) X)
    (nz : h.weight i Q x ≠ 0) (free : ¬h.isTip x) :
    let d : Data := ((rows,points),L,X)
    let z := run (((n,m),h.CutId i,h.target i Q),d)
    z.1.1 = d ∧ Beta h i Q X z.1.2.1 ∧
      (∀ v, Trail.unitOf z.1.2.2.1 v + Trail.unitOf z.1.2.2.2 v = h.lifted i Q v) ∧
      z.2 ≤ (50501+2*c+4*b)*(X.size+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨E,read⟩ := sel.schedule
  obtain ⟨back,bits,tm⟩ := Schedule.realPart_spec read ok basis display hi outside nz free
  obtain ⟨same,output,pt⟩ := Schedule.projection_spec read bits ok hi project
  simp only [run,Cost.bind,frame,back,same]
  refine ⟨trivial,E.output read bits,output,?_⟩
  ring_nf at tm pt ⊢
  omega

theorem run_price :
    ∃ C, ∀ {n m k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {x : Node n m}
      {Q : UMP.Selection m} {X : Array ℕ} {L : Trail.Library}
      {rows : Array Tree.Row} {points : Tour.Points} {rot : ℕ → ℕ},
      Trail.Valid h L → Tree.Chart G s rows →
      Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt points) →
      h.family.keep k i → Recorded (Q ∩ h.pairs i) X →
      h.weight i Q x ≠ 0 → ¬h.isTip x →
      let d : Data := ((rows,points),L,X)
      let z := run (((n,m),h.CutId i,h.target i Q),d)
      z.1.1 = d ∧ Beta h i Q X z.1.2.1 ∧
        (∀ v, Trail.unitOf z.1.2.2.1 v + Trail.unitOf z.1.2.2.2 v = h.lifted i Q v) ∧
        z.2 ≤ C*(X.size+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨c,out⟩ := Trail.outside_price
  obtain ⟨b,proj⟩ := Trail.project_price
  refine ⟨50501+2*c+4*b,?_⟩
  intro n m k i G s t a h x Q X L rows points rot ok basis display hi sel nz free
  exact run_spec out proj ok basis display hi sel nz free

end GMP.Panels.Decoder

