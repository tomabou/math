import FastLDMI.Global.Finder.Spent
import FastLDMI.Summit.Run

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]
variable {S₁ S₂ : ℝ}


open Global.Finder.Path

theorem swap_kept (p : Glen.Plan kern K v M β R)
    (s : Redo.Scale kern ε S₁ S₂ b c v.len v.len N ((R+1)*M) M u u)
    (a : Prepared M R y.chart X L) (r : ∀ e, y.chart.tight ∅ e → e = ∅)
    (z : y.chart.Step t d A) :
    (swap kern v M s.pos X L y.chart A t d).Ensures
      (Reframe.Preserved (plant y.chart) (plant (y.chart.forward A t d 0)) (axes t d) X L)
      (Reframe.fee b c ε N v.len M β (R+1) (axes t d).card u) := by
  have e := Reframe.exchange z a.nonneg r a.matched a.forest a.normal
  have w : Scant.Setup kern.thin K v v M β (R+1) :=
    ⟨by have := p.large; omega,by have := p.base; omega,p.base,p.thin,
      by have := p.bits;omega,by have := p.log;omega⟩
  have cap : Meter.Cap M univ X ((R+1-1)*M) := by simpa using a.bound
  have f := Reframe.run_preserved s w cap e
  rw [show (plant y.chart).mate = mate from rfl,
     show (plant (y.chart.forward A t d 0)).mat = Matrix.of A from rfl] at f
  unfold swap table
  exact f

theorem fix_kept (p : Glen.Plan kern K v M β R) (h : Prepared M R F X L)
    (r : ∀ e, F.tight ∅ e → e = ∅) (z : F.Step t d A)
    {q : Marked.State T I K}
    (sat : F.saturated t d)
    (g : Reframe.Preserved (plant F) (plant (F.forward A t d 0)) (axes t d) X L q) :
    let F₁ := F.forward A t d 0
    let F₂ := F.forward A t d 4
    let s := Dell.run kern v M R (axes t d) mate (plant F₁).pay (plant F₂).pay q.1 q.2
    Transfer M R (axes t d) X s.val.1 := by
  have all := Global.Finder.Quiet.removed z h.nonneg sat r g
  obtain ⟨H,o,e,n,j,w⟩ := g.1
  have f := (Distance.pivotAt z h.matched).forest h.forest.toSurface o
  have u := whole (lifted _ _ _ _) (fun i => (Crossing.axes_stable F t d i).symm)
    z.newAlt f n (pre_cap j h.bound)
    (.inl (w ⟨invol,Crossing.separate_before h.nonneg r z.chosen⟩))
  have a := Crossing.paid z h.matched h.forest o
  have l := Hill.switch p (by decide : 0 ≤ 4) f z.newAlt a z h.nonneg r
  have b {Y N} (k : Dell.Converted M (axes t d) (plant (F.forward A t d 0)) (plant (F.forward A t d 4))
      q.1 Y H N) : Hill.Billed M (axes t d) Y := by
    apply Hill.switch p le_rfl k.repair.new z.newAlt _ z h.nonneg r
    exact fun i hi => (k.single (inl i) rfl).trans (a i hi)
  obtain ⟨J,c,t,w⟩ := Hill.finish p u e l b
  refine ⟨q.1,⟨fun i j => (o.overlay.same i j trivial trivial).symm,all⟩,spent c R,?_⟩
  have u := Meter.credit_nonneg (M^2) R le_rfl (pre_shift M j)
  simp only [Meter.credit,mul_zero,add_zero,sub_nonneg] at u
  exact u

end
end FastLDMI.Summit
