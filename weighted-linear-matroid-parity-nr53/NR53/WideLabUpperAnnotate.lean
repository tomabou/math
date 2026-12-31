import NR53.WideLabUpperTapeOld
import NR53.CableEntry

/-! Keep old slot data paired with each verified local request. -/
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

variable {κ : Archive F I}

theorem Kept.annotate {α : Upper I} (c : Kept κ.Known r o α ρ π p s P₀ A₀)
    (feed : κ.Feed Δ π' K σ) (eq : ∀ i ∈ α.zone, π i = π' i)
    (g : FitsInside α.full A₀ (physical K)) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Annotated κ σ Δ) r o α ρ π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | real h =>
    obtain ⟨q,e⟩ := h.annotate feed eq g pre co dis showing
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
    obtain ⟨b,z⟩ := req.compute a.operator a.confined co pre dis t x.remote u
    rw [nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨req,req.ready feed eq (fun i e j f => g i j ⟨e,f⟩) (a.confined.thenOp x) u z⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => (e i h).1.trans (eq i h)) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

theorem Kept.annotated {α : Upper I} (c : Kept κ.Known r 0 α ρ π p s P₀ A₀)
    (cross : ∀ i k, α.full.together i k → A.val (axis F i) (axis F k) = 0)
    (feed : κ.Feed Δ π (forestForm A A₀) σ) :
    Kept (Annotated κ σ Δ) r 0 α ρ π p s P₀ A₀ :=
  (c.annotate feed (fun _ _ => rfl) (c.clean.build.surface cross)
    (fun z => ⟨z,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1

end Upper
end NR53.Wedge.Spin.Deferred
