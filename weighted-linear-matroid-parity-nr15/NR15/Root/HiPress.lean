import NR15.Root.HiLimits
import NR15.Root.HiResumed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}

open scoped symmDiff
theorem Resting.press (a : Resting t x j) (d : 0 < δ) (u : Renew.Small x (Study.span t))
    (g : Window.Stored (warehouse x) K) :
    Press.Ready δ t x x.1.1 (batch t) (batch t) (buffer t) (depth t) := by
  have e : Press.changed t x x.1.1 = 0 := by
    change 2*#((t.read x).chosen ∆ (t.read x).chosen) +
      #((t.read x).live \ (t.read x).live) = 0
    simp
  refine ⟨a.legal,d,batch_lo t,(width_floor t).trans (buffer_N t),by rw [e,add_zero],
    ⟨_,(span_le t).trans (buffer_N t),u,buffer_small t⟩,
    ⟨total (size t),rank (size t),radius (size t),(sized t).pos,?_,?_⟩⟩
  · have l := radius_le t a.room.le
    have w := Rounds.key_sound a.legal.initial.full.ready a.legal.initial.ordered
    have r := (sized t).threshold_pos
    intro i
    refine (count_bound (N:=wide t) (R:=high t) (L:=(stretch t)^2) w g.depth l i).trans
      ((a.tall i).trans ?_)
    unfold depth;omega
  have r := (sized t).threshold_pos
  unfold depth batch
  omega

theorem March.light (a : March t x j K) (h : Renew.Fresh x (Study.span t)) :
    Renew.Small (result t x s p) (Study.span t) := by
  obtain ⟨_,_,u⟩ := a.active.sites
  have e : 2 ≤ Study.span t := by
    have := t.bounds
    unfold Study.span;omega
  have f := fits (s:=s) (p:=p) u
  exact Renew.Fresh.moved h e f a.active.sums

end Glide
end NR15.Root.High
