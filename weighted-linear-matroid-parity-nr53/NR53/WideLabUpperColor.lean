import NR53.WideLabUpperLocalPair
import NR53.TraceColor

/-! Every stored column preserves the physical side. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

variable {κ : Archive F I} {m : ℕ} {α₀ : Upper I}

theorem Taped.colors (e : Taped κ.Known r o α₀ ρ π p s P₀ A₀)
    (a : o ≤ m) (b : m < o+α₀.nodes) :
    ∃ j ∈ α₀.zone, (κ.flags m).1 = (κ.axes j).val ∧ κ.col m j = 1 ∧
      ∀ i, κ.col m i ≠ 0 → i ∈ α₀.zone ∧ s j = s i := by
  induction e with
  | real d => exact d.colors a b
  | cut => simp only [nodes] at b; omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ _ x y =>
    rw [nodes,← Nat.add_assoc] at b
    rcases lt_or_ge m (o+α.nodes) with t|t
    · obtain ⟨i,h,u,v,w⟩ := x a t
      exact ⟨i,.inl h,u,v,fun k z => ⟨.inl (w _ z).1,(w _ z).2⟩⟩
    obtain ⟨i,h,u,v,w⟩ := y t b
    exact ⟨i,.inr h,u,v,fun k z => ⟨.inr (w _ z).1,(w _ z).2⟩⟩
  | @raise o α _ _ _ _ _ _ _ j v h _ _ _ held u _ _ g _ _ d x =>
    rw [nodes,← Nat.add_assoc] at b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with t|t
    · subst m
      rw [d.row]
      exact ⟨j,held,d.pin,h,fun i z => ⟨Classical.byContradiction fun y => z (g _ y),(u _ z).2⟩⟩
    exact x a t
  | adjust _ _ f x =>
    obtain ⟨i,h,u,v,w⟩ := x a b
    refine ⟨i,h,u,v,fun k z => ⟨(w _ z).1,?_⟩⟩
    rw [← (f i h).2.2.1,← (f k (w k z).1).2.2.1,(w _ z).2]

end Upper
end NR53.Wedge.Spin.Deferred
