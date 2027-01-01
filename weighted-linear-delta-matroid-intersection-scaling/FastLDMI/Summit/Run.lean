import FastLDMI.Summit.Pivot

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


def cost (b c ε : ℝ) (N M R β n p u : ℕ) :=
  100*(n+1) + Reframe.fee b c ε N n M β (R+1) p u + price β R M p

theorem swapped (p : Glen.Plan kern K v M β R)
    (s : Redo.Scale kern ε S₁ S₂ b c v.len v.len N ((R+1)*M) M u u)
    (a : Prepared M R y.chart X L) (r : ∀ e, y.chart.tight ∅ e → e = ∅)
    (z : y.chart.Step t d A) :
    (swap kern v M s.pos X L y.chart A t d).Ensures
      (Reframe.Rebuilt (plant y.chart) (plant (y.chart.forward A t d 0)) (axes t d) X L)
      (Reframe.fee b c ε N v.len M β (R+1) (axes t d).card u) := by
  have e := Reframe.exchange z a.nonneg r a.matched a.forest a.normal
  have w : Scant.Setup kern.thin K v v M β (R+1) :=
    ⟨by have := p.large; omega,by have := p.base; omega,p.base,p.thin,
      by have := p.bits;omega,by have := p.log;omega⟩
  have cap : Meter.Cap M univ X ((R+1-1)*M) := by simpa using a.bound
  have f := Reframe.run_ok s w cap e
  rw [show (plant y.chart).mate = mate from rfl,
     show (plant (y.chart.forward A t d 0)).mat = Matrix.of A from rfl] at f
  unfold swap table
  exact f
end
end FastLDMI.Summit

