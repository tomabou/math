import NR15.Lith.Unique

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith



open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}


open NR15.Labels NR15.Height
variable {f d : Ext F (Fin n → F) →ₗ[F] F}

theorem focus (old : NR53.Feasible A (markedCost c J) L J S)
    (z : Root.NoNeutral A (markedCost c J) L J S)
    (post : NR53.Feasible A (markedCost c K) L K T)
    (uniq : Root.NoNeutral A (markedCost c K) L K T)
    (v : BaseForm A J S a M) (k : Tight A (markedCost c J) L J S K T)
    (r : Rates a J (markedCost c J) L π)
    (y : Principal (a.used (J ∆ K) T).reverse M N)
    (al : Aligned a α) (e : Built b α π q s P B)
    (l : Legal q s H) (w : Spin.physical (forestForm H B) = M)
    (o : ∀ i ∈ a.cuts T, π i = q i) :
    ∃ X, X.Perm (a.order (J ∆ K)) ∧ Pick α X ∧
    ∃ f d : Ext F (Fin n → F) →ₗ[F] F, Reading f d M N X (a.cuts T) ∧ Watch f d α π q s B X := by
  obtain ⟨p₁,b₁,_⟩ := Labels.pivot v k r y
  obtain ⟨X,j,j'⟩ := ordered al e (J ∆ K)
  have t : Height.Feasible M (a.used (J ∆ K) T) :=
    (Labels.physical v k.sub (List.Perm.refl _)).mpr
      (by rw [symmDiff_symmDiff_cancel_left];exact k.basis)
  obtain ⟨u,g⟩ := p₁.reorder v.alt t.1 t.2 (j'.symm.append_right (a.cuts T))
  have pay : weight π X + weight q (a.cuts T) ≤ 0 := by
    have x := k.exactCost
    rw [slack_formula k.sub] at x
    rw [← Rule.reweight _ π q o,r.singles,Labels.value r j',fee_sum,symmDiff_symmDiff_cancel_left]
    omega
  obtain ⟨f,d,h,l₁,l₂⟩ := pressing e l w
    ⟨(j'.append_right (a.cuts T)).nodup_iff.mpr t.1,u⟩ g (al.separate T) pay
  exact ⟨X,j',j,f,d,h,l₁,l₂,inspect e al ⟨old,z,v,k,p₁⟩ post uniq b₁ r j' h⟩

end NR15.Lith
