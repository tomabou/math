import FastLDMI.Window.Dock.Ashore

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

variable {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {g : V → U}
  {y₀ : Store U K} {t₀ : Finset U} {X₀ : Matrix U U K}
  {M₀ H₀ : Polar.Change U K}

theorem source (d : Recode.Zone C e g) (b : Sealed C x)
    (h : Placed (sites B D) (fare B) x.toBed) :
    Placed (sites B (D ∘ e)) (fare B) (view e g x).toBed := by
  refine ⟨fun i => ?_,fun _ _ k => h.price k⟩
  change sites B D (e (g (x.m (e i)))) = sites B D (e i)
  rw [d.back _ ((b _).mpr (d.mem i)),h.fixed]

theorem viewSite (d : Recode.Zone C e g) (a : W → ℕ) (h : C i) :
    place B (D ∘ e) a (g i) = place B D a i := by
  change place B D a (e (g i)) = _
  rw [d.back _ h]

theorem viewToll (d : Recode.Zone C e g) (a : W → ℕ) (h : C i) (k : C j) :
    toll B (D ∘ e) a (g i) (g j) = toll B D a i j :=
  congrArg₂ (fare _) (viewSite d _ h) (viewSite d _ k)

theorem viewBack (d : Recode.Zone C e g) (m : IsUnit X₀.det)
    (b : Back B (D ∘ e) w (ice (portion e g Q).mate t₀ (view e g x) u) y₀ r X₀)
    (p : 0 ≤ u)
    (i j : V) (v : C i) (h : C j)
    (k : (implant C g X₀)⁻¹ i j ≠ 0) :
    place B D (wait w r) i = place B D (wait w r) j ∧
      x.q i ≤ (view g e y₀).q j + (r - D i w : ℕ) := by
  rw [d.inv m,implant,Tier.Sectional.part_here v h,Matrix.submatrix_apply] at k
  obtain ⟨j₀,z⟩ := b k
  rw [viewSite d _ v,viewSite d _ h] at j₀
  have a := (safe_height (view e g x).q p (idle (portion e g Q).mate t₀) (g i)).trans z
  change x.q (e (g i)) ≤ y₀.q (g j) + (r - D (e (g i)) w : ℕ) at a
  rw [d.back _ v] at a
  exact ⟨j₀,a⟩

theorem run (d : Recode.Zone C e g)
    (b : Port B (D ∘ e) w t₀) (q : Placed (sites B (D ∘ e)) (fare B) (view e g x).toBed)
    (p : Trip (Tier.plain (portion e g Q)) .empty (all U) t₀ 0 u
      (ice (portion e g Q).mate t₀ (view e g x) u) M₀ l y₀ H₀ X₀)
    (j₀ : 0 ≤ u) (k₀ : B.Legal (wait w l.toNat)) :
    Run B D w C x (view g e y₀) l.toNat (implant C g X₀) := by
  have m := b.travel (shifted q j₀) p k₀
  refine ⟨?_,?_,viewBack d (Ferry.total p).2 (b.back (shifted q j₀) p k₀) j₀⟩
  · intro i h
    rw [←viewSite d _ h]
    exact m.fixed _
  intro i j h k e₀
  rw [←viewToll d _ h k]
  exact m.price e₀

end Dock

end
end FastLDMI.Gliding
