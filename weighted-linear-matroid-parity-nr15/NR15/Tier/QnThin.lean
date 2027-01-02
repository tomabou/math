import NR15.Tier.QmBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


structure Sub (Q P : FamilyOut F I) : Prop where
  sub : ∀ ⦃w b x y⦄, Q w b x y → P w b x y
  unit : Q 0 0 1 1
  complete : generatedBy P ≤ generatedBy Q

def trim (P : FamilyOut F I) : FamilyOut F I :=
  fun w b x y => P w b x y ∧ (x = 1 ∨ wipe y ≠ 0)

namespace Sub

variable (h : Sub Q P)
include h

theorem trans (v : Sub R Q) : Sub R P :=
  ⟨fun _ _ _ _ u => h.sub (v.sub u),v.unit,h.complete.trans v.complete⟩

theorem span : generatedBy Q = generatedBy P := by
  refine le_antisymm (Submodule.span_le.mpr ?_) h.complete
  rintro y ⟨w,b,x,g⟩
  exact Submodule.subset_span ⟨_,_,_,h.sub g⟩

theorem realize {V : Set (Wedge.Ext F (I → F))} (e : Realizes p s P V) :
    Realizes p s Q V := ⟨h.unit,fun v => e.bound (h.sub v),h.span.trans e.span⟩

theorem valid (e : ValidAt L P p s) : ValidAt L Q p s :=
  ⟨⟨h.unit,fun v => e.sound.bound (h.sub v),rfl⟩,
    fun v => e.located (h.sub v)⟩

theorem both (v : Sub S R) : Sub (combine Q S) (combine P R) := by
  refine ⟨?_,⟨_,_,_,_,_,_,_,_,h.unit,v.unit,by simp,by simp,by simp,by simp⟩,Submodule.span_le.mpr ?_⟩
  · rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,a,b,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,_,h.sub a,v.sub b,rfl,rfl,rfl,rfl⟩
  rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,a,b,rfl,rfl,rfl,rfl⟩
  exact in_product (h.complete (Submodule.subset_span ⟨_,_,_,a⟩))
    (v.complete (Submodule.subset_span ⟨_,_,_,b⟩))

theorem install (p : I → ℤ) (A : Form F (I → F)) (j : I) (v : I → F) :
    Sub (installed Q p A j v) (installed P p A j v) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ _ ⟨_,_,a,rfl,rfl⟩
    exact ⟨_,_,h.sub a,rfl,rfl⟩
  · refine ⟨_,_,h.unit,?_,?_⟩
    · change Spin.single j v A 1 = 1
      rw [Spin.single,A.one,map_one]
    change focus j (push (rebase j (atPrice p j v)) ((exactForm p A).C 1)) = 1
    rw [(exactForm p A).one,map_one,focus_empty]
  have e := h.span
  unfold generatedBy at e ⊢
  rw [installed,installed,transfer_set,transfer_set,←Submodule.map_span,←Submodule.map_span,e]

theorem prune : Sub (trim Q) P := by
  apply h.trans
  refine ⟨fun _ _ _ _ v => v.1,⟨h.unit,.inl rfl⟩,Submodule.span_le.mpr ?_⟩
  rintro y ⟨w,b,x,v⟩
  by_cases z : wipe y = 0
  · have r : (vac y) • (1 : Wedge.Ext F (I → F)) = y :=
      (sub_eq_zero.mp (show y - vac y • 1 = 0 from z)).symm
    rw [←r]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,0,1,h.unit,.inl rfl⟩)
  exact Submodule.subset_span ⟨w,b,x,v,.inr z⟩

omit h in
theorem self (e : P 0 0 1 1) : Sub P P := ⟨fun _ _ _ _ => id,e,le_rfl⟩

end Sub
end NR15.Tier.Track
