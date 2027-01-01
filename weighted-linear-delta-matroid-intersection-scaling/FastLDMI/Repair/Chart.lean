import FastLDMI.Repair.Location
import FastLDMI.Distance.Travel

/-! # Interpreting a rebuilt store after a tight physical pivot -/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Distance
open Arbor Polar Numeric
noncomputable section
variable {W T I K : Type} [DecidableEq W] [Fintype T] [DecidableEq T]
  [Fintype I] [DecidableEq I] [Field K]
  {S : Chart T I K} {t : Finset T} {d : Finset I} {A : Mat (Axes T I) K}
  {B : Tree T W} {D : MatrixD (Axes T I) W}
  {L M : Matrix (Axes T I) (Axes T I) K} {x y : Store (Axes T I) K}
  {q : Axes T I → ℤ}

omit [Fintype T] [Fintype I] [Field K] [DecidableEq W] in
theorem reserve_cost (S : Chart T I K) (q : Axes T I → ℤ) (t : Finset T) (d : Finset I) :
    cost ((plant S).toll q) (axes t d) = residual S q t d := by
  simp [residual,Input.toll,plant,axes,cost,sum_disjSum,mate,two_mul]
  <;> ring

omit [DecidableEq W] in
theorem pivotAt (a : S.Step t d A) (p : Matched S q) :
    PivotAt (plant S) (plant (S.forward A t d 0)) q (axes t d) := by
  refine ⟨⟨a.alt,a.newAlt,rfl,?_,?_⟩,a.chosen.1.2,a.pivot,?_⟩
  · rintro (i|i|i) <;> simp [plant,mate]
  · rintro (i|i|i) h <;> simp [plant,mate,Chart.forward,flipPrice,LDMI.change] at *
  rw [reserve_cost,p.gap a.chosen.1.1,a.chosen.2,mul_zero]

omit [DecidableEq W] in
theorem Frame.rebuilt (w : Frame B S D x L) (a : S.Step t d A) (p : Matched S x.q)
    (z : Assembled (plant S) (plant (S.forward A t d 0)) (axes t d) x.toBed y L M) :
    Frame B (S.forward A t d 0) D y M ∧ Matched (S.forward A t d 0) y.q := by
  have u := pivotAt a p
  have h := w.forest.toSurface
  refine ⟨⟨w.shape,a.newAlt,⟨w.grid.label,fun i b => w.grid.live _ (mem_sdiff.mp b).1⟩,
    u.forest h z,u.placed h z w.placed ?_ ?_⟩,?_⟩
  · intro j; simp [fare]
  · intro i j k; unfold fare; exact_mod_cast triangle i j k
  intro i b
  obtain ⟨c,n⟩ := mem_sdiff.mp b
  have e := u.singleton h z (i:=inl i) rfl
  simpa [flipPrice,n,Chart.forward,p i c] using e

omit [DecidableEq W] in
theorem SetUp.rebuilt (w : SetUp B S D x) (a : S.Step t d A)
    (z : ∀ L, Forest (plant S) All x L →
      ∃ M, Assembled (plant S) (plant (S.forward A t d 0)) (axes t d) x.toBed y L M) :
    SetUp B (S.forward A t d 0) D y := by
  obtain ⟨L,h⟩ := w.ready
  obtain ⟨M,g⟩ := z _ h.forest
  obtain ⟨u,v⟩ := h.rebuilt a w.price g
  exact ⟨⟨M,u⟩,v⟩

end
end FastLDMI.Distance
