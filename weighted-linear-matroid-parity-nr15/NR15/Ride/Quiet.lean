import NR15.Ride.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ride


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR53.Phase NR53.Substitute.Pool NR15.Boundary
variable {b a : Port.Book F} {K J Z : Selection t.pairs}

structure Quiet (t : Stage F) (V W : t.Snapshot) : Prop where
  step : Action t.array.matrix t.charge V W Counts.zero
  same : V.marks = W.marks
  less : Tail.pending W ≤ Tail.pending V

theorem switch (a : Same t V W) (w : W.valid t.array.matrix t.charge) :
    Quiet t V W := by
  refine ⟨?_,a.marks,by unfold Tail.pending; rw [a.nodes,a.live]⟩
  have h := a.tight (K:=W.chosen) (T:=W.live)
    ⟨w.basis,Finset.Subset.refl _,by change potential _ _ W.chosen W.live - potential _ _ W.chosen W.live = 0; exact sub_self _⟩
  have e : {V with chosen := W.chosen, live := W.live} = W := by
    cases W
    simp [a.nodes,a.dual,a.marks]
  exact e ▸ (Action.tie h : Action t.array.matrix t.charge V _ Counts.zero)

theorem Quiet.on {B : Counts} {r l p k g : ℕ} {U : t.Snapshot}
    (a : Quiet t V W) (z : On t f U V X B r l p k g) :
    On t f U W X B r l p k g := by
  have y := z.quiet (.silent (.start z.valid) a.step a.same) a.less (by decide)
  simpa only [Counts.append,Counts.zero,add_zero,mul_zero] using y

theorem before {U : t.Snapshot} (a : Quiet t U V)
    (y : Next t f V X W Y m) : Next t f U X W Y m :=
  fun D B r l p k g z => y D B r l p k g (a.on z)

theorem after {U : t.Snapshot} (y : Next t f V X W Y m) (a : Quiet t W U) :
    Next t f V X U Y m := by
  intro D B r l p k g z
  obtain ⟨_,_,_,_,_,_,v,i,j⟩ := y D B r l p k g z
  exact ⟨_,_,_,_,_,_,a.on v,i,j⟩


end NR15.Ride
