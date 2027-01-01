import FastLDMI.Global.Finder.Exchange
import FastLDMI.Summit.Series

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

def Local (h : Handler T I K) (M R : ℕ) :=
  ∀ {y : Numeric.Face T I K} {X L t d A}, Prepared M R y.chart X L →
    (∀ e, y.chart.tight ∅ e → e = ∅) →
    y.chart.Step t d A → y.chart.saturated t d →
    let Q := (y.markedPivot A t d).chart
    let p := h.exchange X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay
    Transfer M R (axes t d) X p.val.1

theorem local_handler (p : Glen.Plan kern K v M β R)
    (s : Redo.Scale kern ε S₁ S₂ b c v.len v.len N ((R+1)*M) M u u) :
    Local (handler (K:=K) kern v M R s.pos) M R := by
  intro y X L t d A a r z sat
  have f := swap_kept p s a r z
  have k := fix_kept p a r z sat f.1
  obtain ⟨val,tm⟩ := pivot_ok kern v M R s.pos X L y.chart A t d
    (plant (y.markedPivot A t d).chart).pay
  dsimp only [handler]
  rw [val]
  exact k

theorem local_positive (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) :
    Local (positive q.kernels K m i N u data h) data.M (largeLimit N) :=
  local_handler (plan q K h) (scale q h.size)

end
end FastLDMI.Summit
