import NR53.FoldShear

/-! Reassemble a new level using its exposed responses. Stored input
families may change their tight presentation but must agree on all
full responses at every weight. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold

theorem reflect_raw (r : Parallel P₀ Q₀) :
    Parallel (installed P₀ p A j v) (installed Q₀ p A j v) := by
  intro w x
  rw [installed_raw w x,installed_raw w x]
  exact exists_congr (fun y => and_congr_left (fun _ => r w y))

theorem project (z : Parallel P₀ Q₀)
    (t : ValidAt L P₀ p s)
    (e : ∀ i, s i % 2 = 1) (a : Legal p s A) (h : Allowed p s j v)
    (g : Realizes (stretch p j 1) s (installed Q₀ p A j v) (stars F j L)) :
    ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s (installed P₀ p A j v) (stars F j L) := by
  have d : Related P₀ (installed Q₀ p A j v) (single j v A) := by
    intro w x
    exact ((reflect_raw z _ _).symm).trans (installed_raw w x)
  exact fun _ => installed_valid e a h t.sound
    (earlier_span e a h zero_lt_one t.sound d g)

theorem rejoin (t : ValidAt L P₀ p s) (o : ∀ i, s i % 2 = 1)
    (a : Legal p s A) (b : Allowed p s j v)
    (g : Realizes (stretch p j 1) s (installed P₀ p A j v) (stars F j L))
    (e : 0 < l) (u : v' j = 1) (c : Allowed (stretch p j l) s j v') :
    ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
      (installed P₀ p A j (splice j v v')) (stars F j L) := by
  obtain ⟨d,f⟩ := allowed b c e u
  have q := earlier_span o a b zero_lt_one t.sound installed_raw g
  intro m h
  apply installed_valid o a d t.sound _ h
  unfold peak
  rw [f]
  exact q

theorem fuse_raw (z : K.val = 0) (u : v' j = 1) :
    Parallel (installed P₀ p A j (splice j v v'))
      (installed (installed P₀ p A j v) q K j v') := by
  intro w x
  rw [installed_raw w x,installed_raw w x]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨_,(installed_raw _ _).mpr ⟨_,h,rfl⟩,single_splice z u y⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨b,m,rfl⟩ := (installed_raw _ _).mp h
    exact ⟨b,m,(single_splice z u b).symm⟩
end Fold
end Spin
end NR53.Wedge
