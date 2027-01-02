import NR53.PeelLicense

/-! Adjacent positive records with the same pivot share a clock. In the merge case, adjacent indices from distinct subtrees cannot have the same pivot. -/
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

theorem Kept.at_rate (c : Kept κ.Known r o α π p s P₀ A₀)
    (lo : o ≤ o') (hi : o' < o + α.nodes) :
    ∃ j ∈ α.zone, (κ.flags o').1 = (κ.axes j).val ∧
      (o'+1 = o + α.nodes → (κ.flags o').2.2.1 + (κ.flags o').2.2.2.1 = p j) := by
  induction c with
  | void | pair => simp [Structure.nodes] at hi;omega
  | @merge idx α β π p s P₀ Q₀ A₀ R g f d ih ik =>
    rw [Structure.nodes,← Nat.add_assoc] at hi ⊢
    by_cases m : o' < idx + α.nodes
    · obtain ⟨j,w,h,r⟩ := ih lo m
      exact ⟨j,.inl w,h,fun e => r (by omega)⟩
    obtain ⟨j,w,h,r⟩ := ik (le_of_not_gt m) hi
    exact ⟨j,.inr w,h,r⟩
  | @raise idx α π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    rw [Structure.nodes,← Nat.add_assoc] at hi ⊢
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
    · obtain ⟨k,w,q,_⟩ := ih lo m
      exact ⟨k,w,q,by omega⟩
    exact ⟨j,held,req.pin,fun _ => by rw [req.base,req.time,stretch,ite_eq_left rfl]⟩
  | adjust _ _ b ih =>
    obtain ⟨j,w,q,h⟩ := ih lo hi
    exact ⟨j,w,q,fun e => (h e).trans (b j w).2.1⟩

theorem Kept.same_rate (c : Kept κ.Known r o α π p s P₀ A₀)
    (lo : o ≤ o') (hi : o'+1 < o + α.nodes)
    (eq : (κ.flags o').1 = (κ.flags (o'+1)).1) :
    (κ.flags (o'+1)).2.2.1 = (κ.flags o').2.2.1 + (κ.flags o').2.2.2.1 := by
  induction c with
  | void | pair => simp [Structure.nodes] at hi;omega
  | @merge idx α β π p s P₀ Q₀ A₀ R g f d ih ik =>
    rw [Structure.nodes,← Nat.add_assoc] at hi
    rcases lt_trichotomy (o'+1) (idx+α.nodes) with m|m|m
    · exact ih lo m
    · obtain ⟨j,w,h,_⟩ := g.at_rate lo (by omega)
      obtain ⟨k,v,l,_⟩ := f.at_rate (o':=o'+1) m.ge hi
      have z := κ.axes.injective (Fin.ext (h.symm.trans (eq.trans l)))
      exact (Set.disjoint_left.mp d w (z.symm ▸ v)).elim
    exact ik (by omega) hi
  | @raise idx α π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    rw [Structure.nodes,← Nat.add_assoc] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|m
    · exact ih lo m
    obtain ⟨k,_,w,t⟩ := g.at_rate lo (by omega)
    rw [m] at eq ⊢
    have z := κ.axes.injective (Fin.ext (w.symm.trans (eq.trans req.pin)))
    rw [req.base,t m,z]
  | adjust _ _ _ ih => exact ih lo hi
end Spin

end NR53.Wedge
