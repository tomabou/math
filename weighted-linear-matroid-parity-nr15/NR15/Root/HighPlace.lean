import NR15.Root.HighSurface
import NR15.Root.HighOrigin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Dawn
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Ordinary NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}

theorem placed {s : Ordinary.State F} {u v : Mem ℤ} {L : Prices s.1.rows h}
    (g : 0 < s.1.rows) (w : Ordinary.Valid s)
    (q : Range.Strong L s.1.matrix (fun j => v (2*j.1.val+leg j.2)))
    (r : ∀ i : Fin s.1.rows, u i.val = -(2*L.price i))
    (j : s.1.decode s.2.1 = ∅) (k : singles s = univ) :
    Local L (singles s) (Branched.seed (Ordinary.post s u v)) := by
  obtain ⟨o⟩ := w.order
  have p := Order.physical s.1 o w
  have y : (fun i : Fin s.1.rows => u i.val) = Legs.rowPrice L := funext r
  refine Range.established q p j k g (o.flat _).input o.place.surjective ?_ o.slot
  intro x
  rw [←y]
  exact o.pivot_cost u v x

theorem situated (t : Stage F) : Situated t (frame t) := by
  unfold Situated
  rw [read]
  have d := placed (s:=origin t) (u:=(axial t).2.1) (v:=(axial t).2.2)
    t.bounds.2.1 (units_valid _) (correct t).2.1 (correct t).1.2 (empty t) (live t)
  rw [live] at d
  exact d

end Dawn
end NR15.Root.High
