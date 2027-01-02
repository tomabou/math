import NR15.Root.MdPublish
import NR15.Tier.YyEcho
import NR15.Root.MdExtracted
import NR15.Root.MdQuiet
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
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}
open NR15.Tier.Track
variable {gate : Set I → Prop}
theorem Kept.observeSound (c : Kept (Resonant gate Δ κ.Known) r o α π p s P₀ A₀)
    (eq : ∀ i ∈ α.zone, π i = π' i ∧ s i = s' i)
    (g : FitsInside α A₀ Dₐ) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Resonant gate Δ (Probe κ π' s' Dₐ)) r o α π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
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
    obtain ⟨b,z⟩ := req.1.compute a.operator a.confined co pre dis t x.remote u
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨⟨req.1,eq,z,fun i e j f => g i j ⟨e,f⟩⟩,req.2⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => ⟨(e i h).1.trans (eq i h).1,(e i h).2.2.trans (eq i h).2⟩) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

end Spin
end NR53.Wedge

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

open NR15.Tier.Track
variable {κ : Archive F I} {Dₐ : Matrix I I F}
variable {gate : Set I → Prop}
theorem Kept.observeSound {α : Upper I} (c : Kept (Resonant gate Δ κ.Known) r o α ρ π p s P₀ A₀)
    (eq : ∀ i ∈ α.zone, π i = π' i ∧ s i = s' i)
    (g : FitsInside α.full A₀ Dₐ) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Resonant gate Δ (Probe κ π' s' Dₐ)) r o α ρ π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | real h =>
    obtain ⟨q,e⟩ := h.observeSound eq g pre co dis showing
    exact ⟨.real q,e⟩
  | cut d h k v m => exact ⟨.cut d h k v m,showing⟩
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.build
    have gb := r.clean.build
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih (fun i h => eq i (.inl h)) a pre co left showing
    obtain ⟨w,u⟩ := ik (fun i h => eq i (.inr h)) b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [nodes,← Nat.add_assoc]
    exact ⟨.merge v w d,u⟩
  | @raise idx α ρ π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.build
    obtain ⟨w,t⟩ := ih eq (a.down g cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.1.compute a.operator a.confined co pre dis t x.remote u
    rw [nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨⟨req.1,eq,z,fun i e j f => g i j ⟨e,f⟩⟩,req.2⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => ⟨(e i h).1.trans (eq i h).1,(e i h).2.2.1.trans (eq i h).2⟩) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

end Upper
end NR53.Wedge.Spin.Deferred

