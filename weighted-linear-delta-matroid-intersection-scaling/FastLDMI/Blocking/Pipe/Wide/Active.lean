import FastLDMI.Blocking.Pipe.Wide.Admit

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

namespace Admitted
variable (e : Wide.Admitted x bal u live k) (a : Covers x d k c t)
include e a

theorem activation :
    (chosen x bal u).value.live = live ∧
    (source x bal u).Exact u.avail u.sources live (chosen x bal u).value.page ∧
    (chosen x bal u).cost*meterScale d +
      Screen.total t d.successes (chosen x bal u).value.page ≤
        refreshBudget d t 2 u.ids.toFinset.card + Screen.total t d.successes u.pages := by
  have v := Screen.refresh_ok e.cursors (e.price a) (e.good a)
  have w := Screen.refresh_raw e.cursors (e.price a) (e.good a) bal.top
  simp only [chosen,activate_value,writeSet_value]
  refine ⟨v.1,v.2,?_⟩
  have n : 75+d.capacity*4 ≤ every d t := by unfold every;omega
  have f := Nat.mul_le_mul_right (meterScale d) n
  change ((source x bal u).refresh u.avail u.sources u.ids.toFinset u.pages).cost *
    meterScale d + Screen.total t d.successes
      ((source x bal u).refresh u.avail u.sources u.ids.toFinset u.pages).value.page ≤
    every d t * meterScale d + Screen.total t d.successes u.pages + marking d t * u.ids.toFinset.card at w
  rw [add_mul,refreshBudget,mul_two,add_mul (every d _)]
  unfold source at w
  omega

theorem entered : (enter x bal u).value = initial x bal u live := by
  have r := (e.activation a).1
  have v := Ticket.offer_value u.raw _ u.claims u.ids e.paired (e.refreshed a).2.1
  simp only [chosen,data] at r
  simp only [enter,r,subtract_eq,palette_value,v,initial,chosen,data,BandInput.color,asks]

theorem ready : BandInput.Swift.Ready u (enter x bal u).value := by
  rw [e.entered a]
  exact ⟨e.toRoom,e.guide,e.colors,rfl,rfl,rfl,e.accurate a⟩

end Admitted


end
end FastLDMI.Blocking.Tree.Tier.Wide
