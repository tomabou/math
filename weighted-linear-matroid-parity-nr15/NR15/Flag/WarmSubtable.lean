import NR15.Flag.WarmRelatives
import NR15.Flag.WarmCoordinate
import NR15.Flag.WarmPaired
import NR15.Flag.WarmIncoming
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open Station.Menu Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N M m m' n o i k : ℕ}
    {x y : Cabinet F} {E : Pullback F N} {E' : Pullback F M}
    {σ : Fin N → Fin M} {π : (Fin N → F) →ₗ[F] (Fin M → F)}
    {U V : Chamber.Cell F N m} {U' V' : Chamber.Cell F M m'}
    {P Q : Mix.Reg F N} {P' Q' : Mix.Reg F M}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {Y : Fin N → Fin N → F}
    {s' : Fin M → ℤ} {ξ' : Mem ℕ} {Y' : Fin M → Fin M → F}
    {p : Level.Sound N x} {q : Fold.Slot x} {w : Wharf.Form F}

/-- A permanent wire can be read on both sides of a change. -/
def WireAt (Q : Mix.Reg F N) (Q' : Mix.Reg F M)
    (π : (Fin N → F) →ₗ[F] (Fin M → F)) (i : ℕ) :=
  ∃ v, Q false i v ∧ Q' false i (π v)

/-- Access to a subfamily of fixed rows and younger physical axes. -/
structure Subtable (P : Mix.Reg F N) (ξ : Mem ℕ) (Q : Mix.Reg F N)
    (Y : Fin N → Fin N → F) : Prop where
  axis : ∀ i : Fin N, ∀ v, P false (ξ i.val) v → v = Y i
  arm : ∀ j v, Q false j v → ∀ u, P false j u → u = v

namespace Subtable
theorem arrival (a : Ramp.Remote k n ξ Q)
    (keys : Function.Injective fun i : Fin N => ξ i.val)
    (t : Fin N) : Subtable (Bottom.arriving s ξ Q w p q t Y) ξ Q Y := by
  constructor
  · rintro i v (⟨j,_,e,_,rfl⟩|⟨_,m⟩)
    · rw [keys e]
    exact (a.apart _ _ _ m i rfl).elim
  rintro j v m u (⟨l,_,e,_,_⟩|⟨_,h⟩)
  · exact (a.apart _ _ _ m l e).elim
  exact a.valid _ _ _ _ _ h m

variable (f : Subtable P ξ Q Y) (g : Subtable P' ξ' Q' Y')
    {a : Fin N → F} {b : Fin M → F}
include f g

theorem forward (h : WireAt Q Q' π i)
    (u : P false i a) (u' : P' false i b) : b = π a := by
  obtain ⟨v,e,e'⟩ := h
  rw [f.arm i _ e _ u,g.arm i _ e' _ u']

theorem surface (i : Fin N) (j : Fin M) (h : Y' j = π (Y i))
    (u : P false (ξ i.val) a) (u' : P' false (ξ' j.val) b) : b = π a := by
  rw [f.axis i _ u,g.axis j _ u',h]

end Subtable

namespace Wharf
variable {v : Form F} {j : ℕ}
/-- Prior packet equality with every live arm accessible at its real address. -/
structure Served (Q : Mix.Reg F N) (Q' : Mix.Reg F M)
    (π : (Fin N → F) →ₗ[F] (Fin M → F))
    (w v : Form F) (i j : ℕ) : Prop extends PriorMatch w v i j where
  reads : ∀ k < Bottom.sizeOfCard w.1 i, WireAt Q Q' π (live w i k)
end Wharf
end NR15.Flag.Aux
