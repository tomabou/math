import NR15.Port.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}


open NR53.Branched.Restart
open NR53.Postorder.Split.Pages.Compressed
open NR53.Repair.Actual.Middle.Veil.Release

theorem Polished.good (c : Polished t x) :
    Ready t (t.read x) (t.read x).live (issue t x) ∧ Ordered (issue t x) := by
  obtain ⟨⟨nz,e,τ,α,P,A₀,A,g⟩,sorted,sz,cap,_⟩ := c.extracted
  have v := c.records (Locates.loc g.identified)
  obtain ⟨q,Q,A₁,B,a,b',j',k',r'⟩ := g.correct v
  refine ⟨⟨_,nz,e,_,_,_,_,_,_,_,_,_,⟨g.seats,raw_ground _,a,b',j',k',
    g.identified.addr,g.identified.labels,?_,rfl,c.prepared,c.simple,c.orient g.identified,
    g.bounded.trans c.stored.rows,dimension e,c.limit cap,c.bars (g.levels sz)⟩,r'⟩,
    g.sorted sorted⟩
  intro i
  rw [raw_zone,g.first.zone]
  exact g.identified.real i

theorem depart (c : Station.Trimmed t x (span t)) :
    Ready t (t.read x) (t.read x).live (start t x) ∧ Ordered (start t x) :=
  (polish c).good

theorem Polished.openInput (c : Polished t x) :
    NR53.Postorder.Split.Pages.OpenInput (press x).1.1.2.1
      (renew (Digit.width x) (press x).2 (press x).1.2) [] := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := c.extracted.1
  exact v.openInput


end NR15.Port
