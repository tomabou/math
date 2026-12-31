import NR53.CableSignal

/-! P.15. Read the two physical pins and the conservation of the side from any index in the postorder traversal. -/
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
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

theorem Kept.point (c : Kept (Measured κ σ Δ) r o α π p s P₀ A₀)
    (lo : o ≤ o') (hi : o' < o + α.nodes) (eq : ∀ i ∈ α.zone, s i = t i) :
    ∃ j a, Point κ σ Δ t o' j a := by
  induction c with
  | void | pair => simp [Structure.nodes] at hi; omega
  | @merge idx α β π p s P₀ Q₀ A₀ R g f d ih ik =>
    rw [Structure.nodes,← Nat.add_assoc] at hi
    by_cases m : o' < idx + α.nodes
    · exact ih lo m (fun i h => eq i (.inl h))
    · exact ik (le_of_not_gt m) hi (fun i h => eq i (.inr h))
  | @raise idx α π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    rw [Structure.nodes,← Nat.add_assoc] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
    · exact ih lo m eq
    · exact ⟨j,req.point pos held h small eq⟩
  | adjust _ _ b ih => exact ih lo hi (fun i h => (b i h).2.2.trans (eq i h))

theorem Point.same (m : Point κ σ Δ s o j a) (m' : Point κ σ Δ s o' k i)
    (e : (κ.flags o).1 = (κ.flags o').1)
    (z : ∀ i ∈ Δ, κ.zone o i ↔ κ.zone o' i) : onSide Δ s a = onSide Δ s i := by
  rw [m.pivot,m'.pivot] at e
  have r := κ.axes.injective (Fin.ext e)
  obtain ⟨Z,n,g,w⟩ := m.side
  obtain ⟨Y,u,v,t⟩ := m'.side
  have p : Z.Perm Y := by
    apply (List.perm_ext_iff_of_nodup n u).mpr
    intro b
    rw [g b,v b]
    exact and_congr_left (fun h => (m.area _).symm.trans ((z b h).trans (m'.area _)))
  rw [w,t,r,reorder_cost p s]
end Spin

end NR53.Wedge
