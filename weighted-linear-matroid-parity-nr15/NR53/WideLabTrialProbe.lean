import NR53.CableEntry

/-! The column trace gives a pointwise test on each positive node, independently of the eventual marked support. -/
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

structure Probe (κ : Archive F I) (π' s' : I → ℤ) (D₀₀ : Matrix I I F)
    (o : ℕ) (L : Set I) (π p s : I → ℤ) (l : ℤ) (j : I) (v : I → F) (U : Op) : Prop where
  old : κ.Known o L π p s l j v U
  same : ∀ i ∈ L, π i = π' i ∧ s i = s' i
  tip : ∀ i, κ.past o i = tipForm U j (axis F i)
  contact : ∀ i ∈ L, ∀ j ∈ L, physical (form U) i j = D₀₀ i j

set_option maxHeartbeats 1700000 in
theorem Kept.observe (c : Kept κ.Known r o α π p s P₀ A₀)
    (eq : ∀ i ∈ α.zone, π i = π' i ∧ s i = s' i)
    (g : FitsInside α A₀ Dₐ) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Probe κ π' s' Dₐ) r o α π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | void => exact ⟨.void,showing⟩
  | pair d y m => exact ⟨.pair d y m,showing⟩
  | @merge idx α β π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.built
    have gb := r.clean.built
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih (fun i h => eq i (.inl h)) a pre co left showing
    obtain ⟨w,u⟩ := ik (fun i h => eq i (.inr h)) b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.merge v w d,u⟩
  | @raise idx α π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.built
    obtain ⟨w,t⟩ := ih eq (g.down a cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.compute a.operator a.confined co pre dis t x.remote u
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨req,eq,z,fun i e j f => g i j ⟨e,f⟩⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => ⟨(e i h).1.trans (eq i h).1,(e i h).2.2.trans (eq i h).2⟩) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

end Spin
end NR53.Wedge
