import NR15.Tier.TicketTier
import NR15.Tier.Choices
import NR15.Tier.StarAxes

/-! There is one central coordinate for each child and one separate
coordinate for each of its arms. A legal odd ticket selects at most
one arm from each child. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 Builder Finset
variable {F H W : Type} {x : Builder.Input F}
  {o : Fin (count x) → H} {leg : Y x → B x ⊕ W}

structure Groups (o : Fin (count x) → H) (leg : Y x → B x ⊕ W) : Prop where
  separate : ∀ i j, leg (i,true) ≠ leg (j,false)
  shared : ∀ i j, leg (i,false) = leg (j,false) ↔ o i = o j
  arms : ∀ i j, leg (i,true) = leg (j,true) → i = j

namespace Groups
variable (g : Groups o leg)
include g

theorem stars : Stars x leg :=
  ⟨g.separate,fun i j e => congrArg (fun t => leg (t,false)) (g.arms i j e)⟩

theorem iff (A : Ticket x) : Compatible leg A ↔ Set.InjOn o A := by
  constructor
  · intro h i hi j hj e
    exact (h i hi j hj false false ((g.shared _ _).mpr e)).1
  intro h i hi j hj b d e
  cases b <;> cases d
  · exact ⟨h hi hj ((g.shared _ _).mp e),rfl⟩
  · exact False.elim (g.separate _ _ e.symm)
  · exact False.elim (g.separate _ _ e)
  exact ⟨g.arms _ _ e,rfl⟩

def decode (a : Allowed leg) : Choice o := ⟨a.val,(g.iff _).mp a.property⟩

def encode (a : Choice o) : Allowed leg := ⟨a.val,(g.iff _).mpr a.property⟩

theorem left (a : Allowed leg) : g.encode (g.decode a) = a := rfl

theorem right (a : Choice o) : g.decode (g.encode a) = a := rfl

end Groups

end NR15.Tier.Tree
