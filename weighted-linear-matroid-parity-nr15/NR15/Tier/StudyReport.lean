import NR15.Tier.StudyWitness

/-! Strengthen the terminal report by remembering the graph
under the actual, computed changes of basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit
open NR53.Wedge NR53.Skew.Hubs
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

namespace Witness
variable (b : Witness t x)
abbrev X := board (depot x)
abbrev price := evalAt b.n (board (depot x)).1.1.1.2
abbrev ordinary := entries b.n (board (depot x))

theorem observed : Sound b.n (board (depot x)) := by
  have o := b.cert.openFrame.ordered
  unfold anchored at o
  rw [b.q.filed.length] at o
  exact Level.sound b.c.stack.root.data o

theorem priced : ∃ u, Wire.Reader.Source (board (depot x)) b.label b.A u := by
  let z := board (depot x)
  obtain ⟨u,r⟩ := b.q.filed.trace.closed b.c.stack
  obtain ⟨pin,me⟩ := Phys.printed (z:=z) b.c.stack.root.data
  refine ⟨u,?_,b.q.base.alt,?_,?_⟩
  · change Settlement _ _ (Front.paint b.n z.1.1) _ _ (currentPin b.n z) (entries b.n z) u
    rw [pin,me]
    exact b.q.filed.trace.paint.symm ▸ r
  · rw [me]
    refine ⟨b.D.form,fun i k y => ?_⟩
    exact (b.c.stack.root.priced i).lower k (by rwa [matrix_at])
  rw [pin]
  intro i k e
  have p := b.c.stack.root.same i
  have q := b.c.stack.root.same k
  rw [show b.R.hub (b.R.ofAxis i) = b.R.hub (b.R.ofAxis k) from e] at p
  have u := congrArg Fin.val (p.symm.trans q)
  simp only [tint] at u
  change evalAt b.n (Branched.start (depot x) 0).1.1.1.2 i % 2 = evalAt b.n (Branched.start (depot x) 0).1.1.1.2 k % 2
  unfold evalAt
  omega

structure Report (b : Witness t x) where
  E : Type
  V : Type
  [fe : Fintype E]
  [fv : Fintype V]
  [dv : DecidableEq V]
  T : Phys.Board F (Fin b.n) E V
  D : Trail V
  g : E → Bands.Key b.n
  M : Matrix (Fin b.n) (Fin b.n) F → Matrix (Fin b.n) (Fin b.n) F
  U : Axes F b.label
  exact : Print.Exact (board (depot x)) T D g b.label M
  model : Model (board (depot x)) b.mate (fun _ => 0) U T b.A b.ordinary
  interior : ∀ h (d : Fin h ≃ Option E),
    ((T.finish b.price b.ordinary).read b.legs d).Interior
      (D.extend (T.dark b.price) 1) t.array.matrix (take t x) (costAt t x)

attribute [instance] Report.fe Report.fv Report.dv

theorem report : Nonempty b.Report := by
  let z := board (depot x)
  obtain ⟨u,m⟩ := b.priced
  have y := b.observed
  have p := b.q.filed.trace.paint
  have l : Level.Cached b.n z := fun i =>
    b.cert.sums i.val (i.isLt.trans_eq b.q.filed.length.symm)
  have bi := Phys.Reader.binary b.τ
  have lab : Matches (Level.row z b.n) (Front.paint b.n z.1.1) b.label := by
    rw [p]
    exact Bands.matching b.old bi p
  obtain ⟨E,V,_,_,_,T,D,g,M,L,G,c,d⟩ :=
    Bands.compile y.order.parts bi lab m.model
  have h : AtRoot t.array.matrix (take t x) (costAt t x) b.legs
      (Front.paint b.n z.1.1) (leafPrice b.n z) b.price b.label (currentPin b.n z) M b.ordinary := by
    refine ⟨m.legal,m.tones,?_,b.old.paired,?_,?_⟩
    · rw [p]
      exact b.old.side
    · exact (b.q.rates b.cert.full.ready).pair
    intro K
    rw [d]
    exact b.old.bases K
  obtain ⟨_,U,w⟩ := NR15.Trace.lift y (matched b.τ) G (slice_zero y) m.model
  exact ⟨⟨E,V,T,D,g,M,U,⟨y,l,L,G,c,lab⟩,w,
    fun _ a => h.interior (Bands.different b.old bi) c a⟩⟩

end Witness
end NR15.Tier.Study
