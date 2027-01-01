import FastLDMI.Canopy.Issue

/-!
# Charged physical forest export

The program takes only the store and index bounds. Neither the chart,
the missing basis nor a list of the joins is an input. The pair of
rank certificates below is independent of the weights.
-/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
open Scaling

theorem nilPivot [Fintype V] {P : Arbor.Input V K} (p : Alt P.mat) (q : V → ℤ) :
    PivotAt P P q ∅ :=
  ⟨⟨p,p,rfl,by simp,fun i _ => by simp [Polar.flipPrice]⟩,reg_empty _,Pivot.nil _,sum_empty⟩

variable [DecidableEq K] (v : Axis (Axes T I)) (r : Axis I) (m : ℕ)

def run (X : Store (Axes T I) K) := do
  let t ← unroll v X
  issue v r X m t

def task : Task (Store (Axes T I) K) (Canopy (Fin m) I K) := fun X A t =>
  (run v r m X).val = some A ∧ t = (run v r m X).time

theorem deterministic : Task.Deterministic (task (K:=K) v r m) := by
  rintro x y z s t ⟨u,rfl⟩ ⟨q,rfl⟩
  exact ⟨Option.some.inj (u.symm.trans q),rfl⟩

variable [Fintype T] [Fintype I] {F : Numeric.Face T I K} {X : Store (Axes T I) K}
    {L : Matrix (Axes T I) (Axes T I) K}

theorem spec (size : Space v r m n h) (p : Alt F.chart.mat)
    (f : Forest (plant F.chart) All X L) :
    (run v r m X).Ensures (Good F) (2400*(n+1)^2*(h+1)) := by
  have a := nilPivot (P:=plant F.chart) p X.q
  obtain ⟨c,l,t⟩ := Unroll.verified v a f
  have b := issue_spec v r X size p f _ c (l.trans_eq v.length_eq.symm)
  unfold run
  apply after_le t (m:=2140*(n+1)^2*(h+1))
  · have u : (v.len+1)^2 ≤ (n+1)^2 := by gcongr; exact size.fits
    nlinarith only [u,show 1 ≤ (n+1)^2 by exact Nat.one_le_pow _ _ (by omega),
      Nat.zero_le ((n+1)^2*h)]
  exact b

theorem extract (size : Space v r m n h) (p : Alt F.chart.mat)
    (f : Forest (plant F.chart) All X L) :
    ∃ A, Task.Under (task v r m) X A (2400*(n+1)^2*(h+1)) ∧ A.Represents F := by
  obtain ⟨⟨A,e,c⟩,l⟩ := spec v r m size p f
  exact ⟨A,⟨_,⟨e,rfl⟩,l⟩,c⟩

end FastLDMI.Harvest.Code
