import NR53.ReachTaped

/-! After contact redistribution the same postorder slots must describe a clean forest. -/
set_option autoImplicit false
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

open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

inductive Kept (check : Check F I) (r : Bool) :
    ℕ → Structure I → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | void {o : ℕ} {π p s : I → ℤ} : Kept check r o .void π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {o : ℕ} {i j : I} {π p s : I → ℤ} (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k)
      (odd : ∀ i, s i % 2 = 1) :
      Kept check r o (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | merge {o : ℕ} {α β : Structure I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Kept check r o α π p s P₀ A₀) (v : Kept check r (o+α.nodes) β π p s P₁ A₁)
      (e : Disjoint α.zone β.zone) :
      Kept check r o (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {o : ℕ} {α : Structure I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op} {l : ℤ} {j : I} {v : I → F} {h : v j = 1}
      {A : Form F (I → F)}
      (child : Kept check r o α π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ α.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone))
      (entry : check (o+α.nodes) α.zone π p s l j v (A₀.trans (liftAt A j v h))) :
      Kept check r o (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {o : ℕ} {α : Structure I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Kept check r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
      Kept check r o α π' q t P₀ A₀

omit [DecidableEq F] in
theorem Kept.clean {check : Check F I} (e : Kept check r o α π p s P₀ A₀) :
    Clean r α π p s P₀ A₀ := by
  induction e with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g x _ y => exact .raise y a b c d e v f g x
  | adjust _ t g y => exact .adjust y t g

omit [DecidableEq F] in
theorem Kept.taped {check : Check F I} (e : Kept check r o α π p s P₀ A₀) :
    Taped check r o α π p s P₀ A₀ := by
  induction e with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e _ f g x r y => exact .raise y a b c d e f g x r
  | adjust _ t g y => exact .adjust y t g

omit [Fintype I] in
theorem WrittenAt.other (g : WrittenAt σ o L π p s l j v A₀) :
    WrittenAt σ o L π p s l j v A₁ :=
  ⟨g.valid,g.zone,g.time,g.goal,g.prices,g.chose,g.record,g.fav⟩

end Spin

end NR53.Wedge
