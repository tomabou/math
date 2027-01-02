import NR15.Bridge.Real

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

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
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}

theorem inverse (g : Labels.Exchange A L c a₀ J K T M₀ N₀)
    (r : Rates a₁ K (markedCost c J) L ρ)
    (d : Aligned a₁ α) (v : Built b α π q s P B)
    (h : ∀ i, e (a₁.leg i) = a₀.leg i) (x : Pick α X) (y : X.Perm (a₁.order (J ∆ K))) :
    Height.Feasible N₀ (X.map e ++ a₀.cuts T) ∧
    ∀ Y, Height.Below α ρ X Y → ¬ Height.Feasible N₀ (Y.map e ++ a₀.cuts T) := by
  have t : Height.Feasible M₀ (a₀.used (J ∆ K) T) :=
    (Labels.physical g.base g.tie.sub (List.Perm.refl _)).mpr
      (by rw [symmDiff_symmDiff_cancel_left]; exact g.tie.basis)
  have l := (order h y).append_right (a₀.cuts T)
  obtain ⟨u,f⟩ := g.pivot.reorder g.base.alt t.1 t.2 l.symm
  have a : Height.Feasible M₀ (X.map e ++ a₀.cuts T) := ⟨l.nodup_iff.mpr t.1,u⟩
  refine ⟨Height.entire g.base.alt a f,?_⟩
  intro Y z b
  obtain ⟨R,w,p⟩ := Height.pick_remainder v x z.pick z.sub
  obtain ⟨V,j⟩ := Labels.select d v w
  have k : (X.map e ++ a₀.cuts T).Perm (Y.map e ++ a₀.cuts T ++ R.map e) := by
    have r := (p.map e).append_right (a₀.cuts T)
    rw [List.map_append] at r
    refine r.trans ?_
    simpa only [List.append_assoc] using
      ((show (R.map e++a₀.cuts T).Perm (a₀.cuts T++R.map e) from
        List.perm_append_comm).append_left (Y.map e))
  have t₁ := (Height.complementary g.base.alt a f k).mp b
  have non : R.map e ≠ [] := by
    have k := p.length_eq
    rw [List.length_append] at k
    have := z.shorter
    intro r
    have l := congrArg List.length r
    rw [List.length_map,List.length_nil] at l
    omega
  have pos := Labels.positive g.before g.unique g.base (order h j) non t₁
  have sub := Labels.subset j y (fun i m => p.mem_iff.mpr (List.mem_append_right _ m))
  have eq : weight ρ X = weight ρ (Y++R) := (p.map ρ).sum_eq
  rw [BlockStep.append_cost,Labels.value r j,sum_congr rfl
    (fun i b => Labels.negate (w:=markedCost c J) i (sub b)),sum_neg_distrib] at eq
  have := z.cheap
  omega


end NR15.Bridge
