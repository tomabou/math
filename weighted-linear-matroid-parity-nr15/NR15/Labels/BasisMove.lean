import NR15.Labels.Bound
import NR53.TieLabBasisMove
import NR53.PivotTransfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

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

theorem equivalent (d : Aligned a α) (e : Built b α π q s P B)
    (x : BasisMove a G) (N : Matrix (Fin n) (Fin n) F) (T : Selection r) :
    Height.Equivalent α (a.cuts T) (transport G N) N := by
  intro Y h
  obtain ⟨V,g⟩ := select d e h
  have k : (Y++a.cuts T).Perm (a.used V T) := g.append_right _
  have w : {i | i ∈ Y++a.cuts T} = a.domain V T := Set.ext fun _ => k.mem_iff
  rw [Height.Feasible,Height.Feasible,Layout.corners,Layout.corners,w]
  refine and_congr_right fun _ => Repair.Actual.Forest.test ?_ x.unit
  intro i j a₁
  rcases x.group i j a₁ with rfl|⟨k,t,u,rfl,rfl⟩
  · rfl
  exact propext ((on_pair _ _ _ _ _).trans (on_pair _ _ _ _ _).symm)

theorem inverted (d : Rates a J w L ρ)
    (u : ∀ i ∈ a.cuts T, q i = twist (a.used V T) ρ i) :
    weight q (a.cuts T) = 2*NR53.cost L.price (S \ T) := by
  have m : weight q (a.cuts T) = weight (fun i => -ρ i) (a.cuts T) := by
    refine Rule.reweight _ _ _ (fun i h => ?_)
    rw [u i h,twist,Layout.used,ite_eq_left (List.mem_append_right _ h)]
  have z (l : List (Fin n)) : weight (fun i => -ρ i) l = -weight ρ l := by
    induction l with
    | nil => simp
    | cons i l f => rw [weight_cons,weight_cons,f,neg_add]
  rw [m,z,d.singles,neg_neg]


end NR15.Labels
