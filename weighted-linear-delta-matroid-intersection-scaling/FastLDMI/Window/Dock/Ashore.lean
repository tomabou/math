import FastLDMI.Window.Dock.Over

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq T] {a b : W → ℕ} {r p : ℕ}

open Recode
variable {C : V → Prop} {Y₀ : Matrix V V K}

theorem Scene.cross (s₀ : Scene B D w C a r) (d : Positioned B D x a)
    (b : Back B D w x z r A) (g : Tier.Trial.Confined C A) (m : IsUnit A.det)
    (v : ¬(C i ↔ C j)) (h : Table.inBasis A x.B i j ≠ 0) :
    toll B D (a+wait w r) i j ≤ z.q i + z.q j := by
  rw [Table.inBasis,Matrix.mul_apply] at h
  obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨e,f⟩ := mul_ne_zero_iff.mp t
  rw [Matrix.mul_apply] at e
  obtain ⟨l,_,p⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨c,u⟩ := mul_ne_zero_iff.mp p
  rw [Matrix.transpose_apply] at c
  have r₀ := Tier.Sectional.confined_split (Tier.Sectional.confined_inv g m)
  obtain ⟨c₁,c₂⟩ := b c
  obtain ⟨f₁,f₂⟩ := b f
  have j₀ : ¬ (C l ↔ C k) := fun y => v ((r₀ c).symm.trans (y.trans (r₀ f)))
  have j₁ : toll B D a l k ≤ x.q l + x.q k := d.price u
  have j₂ := s₀.both j₀
  rw [←shared s₀.legal s₀.shape c₁ f₁]
  omega

theorem Scene.bridge (s₀ : Scene B D w C a r) (d : Positioned B D x a)
    (p : Run B D w C x y r A) (g : Tier.Trial.Confined C A) (m : IsUnit A.det)
    (k : Welded C x y z A) :
    Positioned B D z (a + wait w r) := by
  constructor
  · intro i
    change place B D (a+wait w r) (z.m i) = place B D (a+wait w r) i
    by_cases h : C i
    · rw [(k.inside _ h).1,add_comm]
      exact same_place s₀.shape (by rw [add_comm];exact s₀.legal) (p.fixed _ h)
    rw [(k.outside _ h).1]
    exact same_place s₀.shape s₀.legal (d.fixed i)
  intro i j t
  by_cases h : C i ↔ C j
  · change toll B D (a+wait w r) i j ≤ _
    by_cases q₀ : C i
    · have q₁ := h.mp q₀
      rw [k.within _ _ q₀ q₁] at t
      rw [(k.inside _ q₀).2.1,(k.inside _ q₁).2.1,add_comm]
      exact (toll_le s₀.shape (by rw [add_comm];exact s₀.legal) i j).trans
        (p.price _ _ q₀ q₁ t)
    have q₁ := mt h.mpr q₀
    rw [k.apart _ _ q₀ q₁] at t
    rw [(k.outside _ q₀).2.1,(k.outside _ q₁).2.1]
    exact (toll_le s₀.shape s₀.legal i j).trans (d.price t)
  rw [k.mixed _ _ h] at t
  exact s₀.cross d (p.back g m k) g m h t

theorem Scene.land (s₀ : Scene B D w C a r) (d : Positioned B D x a)
    (p : Run B D w C x y r A) (f₀ : Applied Q C n L A y)
    (k : Welded C x y z A)
    (u₀ : Recode.Ready Q All n x L) (b : Sealed C x) :
    Positioned B D z (a + wait w r) ∧ Recode.Ready Q All n z (A*L) := by
  have t₀ := s₀.bridge d p f₀.supported f₀.unit k
  refine ⟨t₀,Recode.join u₀ b f₀ k ?_⟩
  intro i j h
  have y := t₀.price h
  unfold fare at y
  omega

end Dock

end
end FastLDMI.Gliding
