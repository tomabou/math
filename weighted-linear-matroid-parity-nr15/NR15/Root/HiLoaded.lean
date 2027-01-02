import NR15.Root.HiScoped

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tuning
open NR53.Wedge NR53.Wedge.Spin NR53.Skew
variable {F I : Type} [Field F] [DecidableEq I]
  {p q s t r f π : I → ℤ} {w b a : ℤ} {x y z g : Ext F (I → F)}
  {B D E G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {A H : Form F (I → F)} {X Y Z W : List I}
  {P Q : FamilyOut F I} {α : Spin.Structure I} {k : Bool} {i j : I}
variable [Fintype I]
  {M N : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {u v d : ℤ} {P' : FamilyOut F I}

variable {δ : Gap I}

variable [DecidableEq F] {σ : Session F I} {Δ : Set I} {K : Matrix I I F}

def Loaded (δ : Gap I) (σ : Session F I) (α : Spin.Structure I)
    (π p s : I → ℤ) (K : Matrix I I F) (Z W : List I) :=
  ∃ u P D, ∃ H : Form F (I → F), Kept (WrittenAt σ) true 0 α (twist (Z++W) π) u (twist (Z++W) s) P D ∧
    Legal u (twist (Z++W) s) H ∧
    (∀ i j, α.together i j → H.val (axis F i) (axis F j) = 0) ∧
    physical (forestForm H D) = K ∧ Bounded δ u H ∧
    (∀ i ∉ α.zone, u i = twist W p i)

theorem load (a₀ : Bounded δ p A) (h : Located δ α)
    (v : Legal p s A) (t : Sides s) (o : Built k α π p s P D)
    (e : Exchange α π p s P D A w b x Z W q Q G H)
    (m : W.Nodup) (l : ∀ i ∈ W, i ∉ α.zone)
    (c : w+weight p W = 0) (a : α.uniform s)
    (tape : Taped (WrittenAt σ) true 0 α (twist (Z++W) π) (twist W q) (twist (Z++W) s) Q G)
    (u : Z.Perm Y) :
    Loaded δ σ α π p s (physical (forestForm H G)) Y W := by
  obtain ⟨_,_,_,f,_⟩ := e.shifted
  have z := (a.change f.pairs).congr (t:=twist (Z++W) s)
    (fun i y => twist_old (fun k => l i k y))
  have y := u.append_right W
  unfold Loaded
  rw [← reorder_price y π,← reorder_price y s]
  have d := a₀.exchange h v t o e m l c
  obtain ⟨R,C₀,k,w⟩ := tape.save
    (odd_twist _ (fun i => by rcases t i with a|a <;> rw [a] <;> decide))
    z (inner_legal α e.legal)
  refine ⟨twist W q,R,C₀,outerBlock α H,k,outer_legal _ e.legal,out_zero _ _,?_,d.outer _,?_⟩
  · have b (x) : (outerBlock α H).C (C₀ x) = H.C (G x) := by
      rw [w,← Form.combine,partition_block]
    apply congrArg physical
    apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ k.clean.built.operator k.clean.built.confined.one,
      ← forestForm_vac _ tape.built.operator tape.built.confined.one,b]
  intro i y
  simp [twist,f.zone i y]

end Tuning
end NR15.Root.High
