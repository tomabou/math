import NR15.Flag.PulseHeavy
import NR15.Flag.PulsePale
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR15.Run NR15.Flag.Ordered NR15.Root.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]

theorem dark_echo (t : ℤ) {a b : Rotor.Input F} (h : a.1 = b.1)
    (k : a.2.1 = b.2.1) :
    Pulse.Echo (Core.View.trigger a t) (Core.View.trigger b t) := by
  rcases a with ⟨u,v,y⟩
  rcases b with ⟨u',v',w⟩
  change u = u' at h
  change v = v' at k
  subst u' v'
  refine ⟨rfl,?_⟩
  intro c j m
  cases c <;> exact ⟨m,rfl,rfl,rfl⟩

theorem pale_echo (t : ℤ) {a b : Pale.Transfer F} (h : a.1 = b.1)
    (k : a.2.2.2 = b.2.2.2) :
    Pulse.Echo (Pale.trigger a t) (Pale.trigger b t) := by
  rcases a with ⟨u,v,y,f⟩
  rcases b with ⟨u',v',w,f'⟩
  change u = u' at h
  change f = f' at k
  subst u' f'
  refine ⟨rfl,?_⟩
  intro c j m
  cases c <;> exact ⟨m,rfl,rfl,rfl⟩

end NR15.Flag.Aux
