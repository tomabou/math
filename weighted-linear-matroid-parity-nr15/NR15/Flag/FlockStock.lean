import NR15.Flag.FlockFront
import NR15.Flag.SignalUpdate
import NR15.Flag.VesselReserve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

open NR53.Skew
variable {R J S t : ℕ} {s : Fin N → ℤ} {ξ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Slot x → ℕ} {A A' C C' : Slot x → Mix.Reg F N}
    {M M' : Mem Mix.Shelf} {Y Y' : Fin N → Fin N → F} {v w : Fin N → F}
    {D : Slot x → Prop}

structure Base (p : Level.Sound N x) (ξ : Mem ℕ) (code : Epoch.Codes)
    (t₀ : Slot x → ℕ) : Prop where
  dim : N ≤ code.1
  order : ∃ clock₀, Clock p t₀ clock₀
  legal : ∀ i : Fin N, ξ i.val = Zone.physical code.1 i.val
  bound : ∀ i : Fin N, Epoch.raw code i.val < 3*code.1
  inj : Function.Injective (fun i : Fin N => Epoch.raw code i.val)

structure Secure (p : Level.Sound N x) (K : ℕ) (t₀ : Slot x → ℕ)
    (q : Slot x) (P : Mix.Reg F N) : Prop where
  valid : Mix.consistent P
  names : ∀ c j v, P c j v → j ∈ keepers K p t₀ q

def atoms (code : Epoch.Codes) (s : Fin N → ℤ) : Mix.Reg F N :=
  Vessel.fieldRows s (Epoch.raw code) (axis F)
def pool (p : Level.Sound N x) (A : Slot x → Mix.Reg F N) (D : Slot x → Prop) : Mix.Reg F N :=
  fun c j v => ∃ q, root p q ∧ D q ∧ A q c j v
def stock (code : Epoch.Codes) (s : Fin N → ℤ) (p : Level.Sound N x)
    (A : Slot x → Mix.Reg F N) (D : Slot x → Prop) :=
  atoms code s ⊔ pool p A D
def lineUp (p : Level.Sound N x) (A C : Slot x → Mix.Reg F N) (n : ℕ) (q : Slot x) :=
  if ticket p q < n then A q else C q
def lot (p : Level.Sound N x) (code : Epoch.Codes) (s : Fin N → ℤ) (ξ : Mem ℕ)
    (A : Slot x → Mix.Reg F N) (Y : Fin N → Fin N → F) :=
  stock code s p A (fun _ => True) ⊔ Vessel.fieldRows s ξ Y
def guests (p : Level.Sound N x) (q : Slot x) (code : Epoch.Codes) (s : Fin N → ℤ)
    (A : Slot x → Mix.Reg F N) :=
  stock code s p A (fun r => rank p r < rank p q)

theorem high_unique (q₂ : root p q) (r₁ : root p r) (u : under p q z) (e : under p r z) :
    q = r := (high_eq q₂ u).symm.trans (high_eq r₁ e)

namespace Base
variable (g : Base p ξ code t₀) (m : ∀ q, root p q → D q → Secure p code.1 t₀ q (A q))

include g
theorem separate (q₂ : root p q) (r₁ : root p r) (u : i ∈ keepers code.1 p t₀ q)
    (e : i ∈ keepers code.1 p t₀ r) : q = r := by
  obtain ⟨z,a,b⟩ := u
  obtain ⟨z',y,c⟩ := e
  obtain rfl := g.order.choose_spec.split g.dim b c
  exact high_unique q₂ r₁ a y

theorem key_inj : Function.Injective (fun i : Fin N => ξ i.val) := by
  intro i j h
  change ξ i.val = ξ j.val at h
  rw [g.legal i,g.legal j] at h
  exact Fin.ext (Nat.add_left_cancel h)

theorem raw_safe (h : atoms code s c i v) : i ∉ Zone.arms code.1 j := by
  obtain ⟨k,_,rfl,_⟩ := h
  exact Zone.raw (by unfold Zone.span;have := g.bound k;omega)

theorem key_safe (a : Fin N) : ξ a.val ∉ Zone.arms code.1 j := by
  rw [g.legal a]
  exact Zone.physical_safe (a.isLt.trans_le g.dim)

theorem stock_valid : (∀ q, root p q → D q → Secure p code.1 t₀ q (A q)) →
    Mix.consistent (stock code s p A D) := by
  rintro m c d j v w (h|⟨q,g₁,k,h⟩) (e|⟨r,g₂,l,e⟩)
  · obtain ⟨a,_,u,_,rfl⟩ := h
    obtain ⟨b,_,y,_,rfl⟩ := e
    exact congrArg _ (g.inj (u.trans y.symm))
  · exact (g.raw_safe h (keeper ((m _ g₂ l).names _ _ _ e))).elim
  · exact (g.raw_safe e (keeper ((m _ g₁ k).names _ _ _ h))).elim
  obtain rfl := g.separate g₁ g₂ ((m _ g₁ k).names _ _ _ h) ((m _ g₂ l).names _ _ _ e)
  exact (m _ g₁ k).valid _ _ _ _ _ h e

include m
theorem immutable (h : stock code s p A D c i v) (a : Fin N) : ξ a.val ≠ i := by
  rintro rfl
  rcases h with ⟨j,_,e,_⟩|⟨q,q₂,d,h⟩
  · rw [g.legal a,Zone.physical] at e
    have := g.bound j
    omega
  exact g.key_safe a (keeper ((m _ q₂ d).names _ _ _ h))

theorem exclusive (q₂ : root p q) (l : ¬D q) (h : stock code s p A D c i v) :
    i ∉ keepers code.1 p t₀ q := by
  intro y
  rcases h with h|⟨r,k,d,h⟩
  · exact g.raw_safe h (keeper y)
  exact l ((g.separate k q₂ ((m _ k d).names _ _ _ h) y) ▸ d)

theorem consistent : Mix.consistent (stock code s p A D ⊔ Vessel.fieldRows s ξ Y) := by
  rintro c d i u v (h|⟨k,_,hk,_,rfl⟩) (e|⟨l,_,hl,_,rfl⟩)
  · exact g.stock_valid m _ _ _ _ _ h e
  · exact (g.immutable m h l hl).elim
  · exact (g.immutable m e k hk).elim
  exact congrArg Y (g.key_inj (hk.trans hl.symm))

omit m in
theorem remote (z : ∀ r, root p r → rank p r < rank p q → Secure p code.1 t₀ r (A r)) :
    Ramp.Remote code.1 (rank p q) ξ (guests p q code s A) := by
  refine ⟨g.stock_valid z,?_,fun _ _ _ h => g.immutable z h⟩
  rintro c j v (h|⟨r,w,d,h⟩)
  · exact g.raw_safe h
  exact fun u => Set.disjoint_left.mp
    (Zone.apart (rank_small g.dim p r) (rank_small g.dim p q) d.ne)
    (keeper ((z _ w d).names _ _ _ h)) u
end Base

theorem guest_sub (g : n = ticket p q ∨ n = ticket p q+1) :
    guests p q code s A ≤ lot p code s ξ (lineUp p A C n) Y := by
  rintro c i v (h|⟨r,l,g₁,h⟩)
  · exact .inl (.inl h)
  have : ticket p r < n := by have := lower g₁;omega
  exact .inl (.inr ⟨r,l,trivial,by rwa [lineUp,ite_eq_left this]⟩)

end Flock
end NR15.Flag.Aux.Ridge
