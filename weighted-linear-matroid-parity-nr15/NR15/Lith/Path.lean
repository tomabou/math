import NR15.Lith.Annihilate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}

theorem Quiet.low (r : v j = 1) (u : Quiet f (.stretchBy l α) π (stretch p j l) s
      (B.trans (liftAt A j v r)) X) (a : Legal p s A) (g : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (e : 0 < l) :
    Quiet f α π p s B X := by
  intro x m w b c d h
  have t := lifted a g h o d e
  rw [map_zero] at t
  exact u x m w b c d t

theorem Quiet.adjust {π' s' : I → ℤ} (u : Quiet f α π' q s' B X)
    (o : Confined B α.zone) (r : Pick α X)
    (h : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = s' i) :
    Quiet f α π p s B X := by
  intro x m w b c d t
  have l : OnAxes α.zone (term F X.reverse) :=
    term_in (fun i k => r.belongs i (List.mem_reverse.mp k))
  have z := o.inside (Set.Subset.refl _) (l.product m)
  rw [Rule.reweight _ π π' (fun i k => (h i (r.belongs i k)).1)] at c
  exact u x m w b c d (reset_outside t z (fun i k => (h i k).2.1) (fun i k => (h i k).2.2))

theorem exposure_pick (e : Built b₀ α π p s P B) (v : Pick α X) :
    ∃ y, Exposure p s (weight π X) (weight s X) (B (term F X.reverse)) y ∧
      weight s X % 2 = 0 := by
  obtain ⟨y,h⟩ := (e.reads _ _ _).mpr ⟨X,v,rfl,rfl,rfl⟩
  exact ⟨y,e.good.sound.bound h⟩

theorem Quiet.sub {f' : Ext F (I → F) →ₗ[F] F} (r : Quiet f α π p s B X) (h : Quiet f' α π p s B X) :
    Quiet (f - f') α π p s B X := by
  intro x m w b c d t
  rw [LinearMap.sub_apply,r x m w b c d t,h x m w b c d t,sub_zero]


end NR15.Lith
