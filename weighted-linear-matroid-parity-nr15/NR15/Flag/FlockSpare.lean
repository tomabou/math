import NR15.Flag.FlockTrunk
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
    {M M' : Ramp.Rack.ListAt} {Y Y' : Fin N → Fin N → F} {v w : Fin N → F}
    {D : Slot x → Prop}

open Ramp.Rack Station.Menu
open NR15.Root
variable {a₀ a₁ : Mix.Shelf} {H : Mix.Reg F N}

def spare (p : Level.Sound N x) (q : Slot x) (code : Epoch.Codes) (s : Fin N → ℤ) (ξ : Mem ℕ)
    (A : Slot x → Mix.Reg F N) (Y : Fin N → Fin N → F) :=
  Vessel.safePart p q s ξ Y (stock code s p A (fun r => r ≠ q))

def slice (p : Level.Sound N x) (q : Slot x) (s : Fin N → ℤ) (ξ : Mem ℕ)
    (Y : Fin N → Fin N → F) (P : Mix.Reg F N) :=
  Vessel.rows p q s ξ Y ⊔ P

theorem split (q₂ : root p q) :
    lot p code s ξ A Y = spare p q code s ξ A Y ⊔ slice p q s ξ Y (A q) := by
  apply le_antisymm
  · rintro c i v ((h|⟨r,y,_,u⟩)|⟨a,_,rfl,w,rfl⟩)
    · exact .inl (.inl (.inl h))
    · by_cases e : r=q
      · exact .inr (.inr (e ▸ u))
      exact .inl (.inl (.inr ⟨_,y,e,u⟩))
    by_cases t : a ∈ Body p q
    · exact .inr (.inl ⟨_,t,rfl,w,rfl⟩)
    exact .inl (.inr ⟨a,mem_sdiff.mpr ⟨mem_univ _,t⟩,rfl,w,rfl⟩)
  rintro c i v (((h|⟨r,y,_,u⟩)|⟨a,_,rfl,w,rfl⟩)|(⟨a,_,rfl,w,rfl⟩|u))
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨_,y,trivial,u⟩)
  · exact .inr ⟨a,mem_univ _,rfl,w,rfl⟩
  · exact .inr ⟨a,mem_univ _,rfl,w,rfl⟩
  exact .inl (.inr ⟨q,q₂,trivial,u⟩)

theorem slice_congr {P P' : Mix.Reg F N} (d : ∀ a ∈ Body p q, Y a = Y' a) (e : P = P') :
    slice p q s ξ Y P = slice p q s ξ Y' P' := by
  subst P'
  have z : Vessel.rows p q s ξ Y = Vessel.rows p q s ξ Y' := by
    ext c i v
    exact ⟨by rintro ⟨a,h,g,u,rfl⟩; exact ⟨_,h,g,u,(d a h).symm⟩,
      by rintro ⟨a,h,g,u,rfl⟩;exact ⟨_,h,g,u,d a h⟩⟩
  rw [slice,slice,z]

theorem spare_congr (u : ∀ r, root p r → r ≠ q → A r = A' r)
    (d : ∀ a, a ∉ Body p q → Y a = Y' a) :
    spare p q code s ξ A Y = spare p q code s ξ A' Y' := by
  have z : pool p A (fun r => r ≠ q) = pool p A' (fun r => r ≠ q) := by
    ext c i v
    exact ⟨by rintro ⟨r,h,t,g⟩;exact ⟨r,h,t,by rwa [← u _ h t]⟩,
      by rintro ⟨r,h,t,g⟩;exact ⟨r,h,t,by rwa [u _ h t]⟩⟩
  have h : Foam.lines s ξ (univ \ Body p q) Y = Foam.lines s ξ (univ \ Body p q) Y' := by
    ext c i v
    exact ⟨by rintro ⟨a,h,g,u,rfl⟩; exact ⟨_,h,g,u,(d a (mem_sdiff.mp h).2).symm⟩,
      by rintro ⟨a,h,g,u,rfl⟩;exact ⟨_,h,g,u,d a (mem_sdiff.mp h).2⟩⟩
  rw [spare,spare,Vessel.safePart,Vessel.safePart,stock,stock,z,h]

theorem leave (g : Base p ξ code t₀) (q₂ : root p q)
    (m : ∀ r, root p r → r ≠ q → Secure p code.1 t₀ r (A r))
    (h : Secure p code.1 t₀ q H) (k : Mix.Records a₀ (slice p q s ξ Y' H)) :
    Mix.Away (spare p q code s ξ A Y) a₀ := by
  intro c i v t d l
  obtain ⟨u,e⟩ := (k d i).mp l
  rcases e with ⟨j,z,rfl,_⟩|e
  · rcases t with f|⟨a,y,x,_⟩
    · exact g.immutable m f j rfl
    obtain rfl := g.key_inj (show (fun i : Fin N => ξ i.val) a =
      (fun i : Fin N => ξ i.val) j from x)
    exact (mem_sdiff.mp y).2 z
  have f := h.names _ _ _ e
  rcases t with t|⟨j,_,rfl,_⟩
  · exact g.exclusive m q₂ (fun n => n rfl) t f
  exact g.key_safe j (keeper f)

end Flock
end NR15.Flag.Aux.Ridge
