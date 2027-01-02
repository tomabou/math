import NR15.Labels.Bound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Below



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



def tilt (π : Fin n → ℤ) (i : Fin n) := ((n:ℤ)+1)*π i - 1

theorem weight_at (π : Fin n → ℤ) (X : List (Fin n)) :
    weight (tilt π) X = ((n:ℤ)+1)*weight π X - X.length := by
  induction X with
  | nil => simp [weight]
  | cons i X ih =>
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih,tilt]
    ring

theorem nonneg (f : NR53.Feasible A w L J S) (u : Root.NoNeutral A w L J S)
    (v : BaseForm A J S a M) (d : Aligned a α) (e : Built b α π q s P B)
    (r : Rates a J w L π)
    (k : Pick α X) (y : Height.Feasible M X) : 0 ≤ weight (tilt π) X := by
  by_cases h : X = []
  · simp [h]
  obtain ⟨V,t⟩ := Labels.select d e k
  have x := Labels.positive f u v t h y
  have l : X.length ≤ n := by
    simpa [List.toFinset_card_of_nodup y.1] using (Finset.card_le_univ X.toFinset)
  rw [weight_at,Labels.value r t]
  have z := le_mul_of_one_le_right (show (0:ℤ) ≤ n+1 by omega) (show 1 ≤ ∑ i ∈ V, pairFee J w i by omega)
  omega

theorem minimal (f : NR53.Feasible A w L J S)
    (v : BaseForm A J S a M) (d : Aligned a α) (e : Built b α π q s P B)
    (r : Rates a J w L π) (j : Tight A w L J S K T)
    (x : X.Perm (a.order (J ∆ K)))
    (k : Height.Below α (tilt π) X Y) (y : Height.Feasible M (Y++a.cuts T)) : False := by
  obtain ⟨V,t⟩ := Labels.select d e k.pick
  have q₀ := f.lower _ _ j.sub ((Labels.physical v j.sub t).mp y)
  have g := j.exactCost
  have nz := L.nonneg S T
  have p : weight π X ≤ weight π Y := by
    rw [Labels.cost r x,Labels.cost r t,symmDiff_symmDiff_cancel_left]
    unfold NR53.slack potential at q₀ g
    omega
  have c := k.cheap
  rw [weight_at,weight_at] at c
  have w := mul_le_mul_of_nonneg_left p (show (0:ℤ) ≤ n+1 by omega)
  have a₀ := k.shorter
  omega


end NR15.Below
