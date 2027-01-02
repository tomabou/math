import NR15.Tier.QoRaised
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Recover

theorem shot_visible {v z : I → F} {d c : F} (h : v j = 0) (e : z ⬝ᵥ v = 1)
    (s : c ≠ 0) : wipe (c • blade j d v) ≠ 0 := by
  intro k
  have a := congrArg (response (coord F j))
    (sub_eq_zero.mp (show c • blade j d v - vac (c • blade j d v) • 1 = 0 from k))
  have y : response (coord F j) 1 = 0 := by simp [response]
  rw [map_smul,direction h,map_smul,y,smul_zero] at a
  have g := (smul_eq_zero.mp a).resolve_left s
  rw [g,dotProduct_zero] at e
  exact zero_ne_one e

def Narrows (T V : Tagged F I I) :=
  ∀ ⦃J j z d v⦄, Shot (T J) j z d v → Shot (V J) j z d v

theorem narrow (B : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F))
    (L : Set I) (P : FamilyOut F I) :
    Narrows (physical L B P) (physical L B (trim P)) := by
  intro J j z d v h
  obtain ⟨w,b,x,c,r,g,t⟩ := h.has
  exact ⟨⟨w,b,x,c,r,⟨g,.inr (shot_visible h.clear h.unit r)⟩,t⟩,h.clear,h.unit⟩

theorem narrowed {T V U : Tagged F I I} (h : Narrows T V)
    (z : Extends j U T p q L J) : Extends j U V p q L J :=
  ⟨z.sub,z.change,fun _ _ _ _ t e => h (z.lift _ _ _ _ t e)⟩

theorem restricted (u : Upper.Build r α ρ π p s P B) (i : Sub Q P) :
    forget (physical α.zone B Q) = Q := by
  funext w d x y
  apply propext
  refine ⟨fun ⟨_,g,_⟩ => g,fun g => ?_⟩
  obtain ⟨X,_,v⟩ := (show forget (physical α.zone B P) w d x y from by
    rw [physical_all u];exact i.sub g)
  exact ⟨X,g,v⟩

end NR15.Tier.Track
