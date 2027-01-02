import NR15.Summit.Exit
import NR15.Root.Output
import NR15.Flag.Reprice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crest

open NR53 NR15.Digit NR15.Flag NR15.Summit NR15.Control NR15.Tier.Study Finset
open NR53.Branched NR53.Substitute.Pool
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x y : Digit.Frame F}
  {g k j h n : ℕ} {σ δ : ℝ} {ι : Type} {T : ι → Stage F} {X : ι → Digit.Frame F}
  {o : Root.Output} {u : Ordinary.Answer}

structure Marked (t : Stage F) (x : Digit.Frame F) : Prop extends
    Station.State t x (span t) where
  marks : (t.read x).marks = (t.read x).chosen
  unique : Root.NoNeutral t.array.matrix (markedCost t.charge (t.read x).marks)
    (t.read x).dual (t.read x).chosen (t.read x).live

namespace Marked
variable (p : Marked t x)

theorem prime (t : Stage F) : Marked t (Prime.frame t) :=
  ⟨Prime.state t,by rw [Prime.read];rfl,(Prime.ready t).unique⟩

include p

theorem opened : Opened t.array.matrix t.charge (t.read x) x :=
  ⟨p.stored,p.prepared,p.unique⟩

theorem feasible : Feasible t.array.matrix (markedCost t.charge (t.read x).chosen)
    (t.read x).dual (t.read x).chosen (t.read x).live := by
  have y := p.prepared.valid
  unfold Snapshot.valid at y
  rw [p.marks] at y
  exact y

theorem truth (q : Root.Correct t x g o) :
    let a := t.read x
    let v := Root.applyAnswer t.pairs x.1.1.1 o
    Root.Capped t.array.matrix (markedCost t.charge a.chosen)
      a.dual a.chosen a.live (chosen t.pairs v.1) (chosen t.rows v.2) g o.1 := by
  have k := q.actual
  simp only at k
  rw [p.marks] at k
  exact k

theorem trimmed : Trims t (t.read x) (t.read (Prune.run t x)) := by
  obtain ⟨f,d,q,s⟩ := Prune.folds t x
  refine ⟨f,q,s,?_⟩
  have m : (t.read (Prune.run t x)).marks = (t.read x).chosen := p.marks
  have c := Consent.vertices t (Prune.run t x)
  rw [d] at c
  change (⟨(t.read x).chosen,(t.read x).live,(t.read (Prune.run t x)).marks,
    (t.read (Prune.run t x)).dual,(t.read (Prune.run t x)).vertices⟩ : t.Snapshot) = _
  rw [m,c,d];rfl

theorem after : Marked t (Prune.run t x) := by
  obtain ⟨_,d,_,_⟩ := Prune.folds t x
  refine ⟨p.trim.toState,p.marks,?_⟩
  rw [d]
  exact p.unique.reprice _

theorem trimGood (a : Clear t (t.read x)) : Station.Trimmed t x (span t) :=
  ⟨p.toState,a.2.ready.simple⟩

end Marked
end NR15.Crest
