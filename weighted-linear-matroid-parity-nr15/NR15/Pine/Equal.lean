import NR15.Pine.Basis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar NR15.Laurel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}
  {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n} {heads : Mem ℕ}


theorem retained (u : Verified n x κ)
    (b : Replayed α q x (Retie.next n κ x.2) A) (v : Proper n x κ μ) :
    Preserved n (proxy x κ) (proxy x (Retie.next n κ x.2)) (plain n κ μ) := by
  let D := Retie.job n κ x.2
  let e : Fin n ≃ Fin D.width := Equiv.refl _
  have r : Postorder.Readable D e (leafValues n x) ∅ (Middle.silent F n) :=
    ⟨fun _ => rfl,fun _ => iff_of_false Bool.false_ne_true id,fun _ h => h.elim⟩
  obtain ⟨β,q,θ,P,B,h,k⟩ := u
  have l : (D.archive e).Span 0 D.count β.zone := by
    have z := k.taped.span
    rw [Nat.zero_add,← h] at z
    exact z
  have f := r.feed (Postorder.sound l)
  have g₀ : Verified n x (Retie.next n κ x.2) := by
    obtain ⟨P',g⟩ := b.kept
    exact ⟨_,_,_,_,_,b.size,g⟩
  have w : Laurel.Run (proxy x κ) (proxy x (Retie.next n κ x.2)) (D.session e) :=
    build (D:=D) (e:=e) rfl (fun _ => rfl) rfl
      (rules ⟨_,_,_,_,_,h,k⟩) (rules g₀) l (rating b) f
  apply retain w f v (fun _ _ _ _ a => a.elim)
  intro k _ i _
  exact ⟨(r.initial Set.univ i trivial).trans (ite_eq_right id),rfl⟩

theorem retain_alike (u : Verified n x κ)
    (b : Replayed α q x (Retie.next n κ x.2) A) (v : Proper n x κ μ) :
    Reel.Alike κ (Retie.next n κ x.2) μ := by
  have h := retained u b v
  refine ⟨h.count,?_,?_⟩
  · intro k d i
    have t := Set.ext_iff.mp (h.group k d) i
    exact Bool.eq_iff_iff.mpr t.symm
  intro k d l
  exact equal d d (h.same k ⟨d,fun ⟨i,g,y⟩ => l ⟨i,y,g⟩⟩)


end NR15.Pine
