import NR15.Tier.SwPairs
import NR15.Tier.SwTest
import NR15.Sameness.Bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}

theorem move_set (h : Built false α π p s P A₀) (u : Pick α Z)
    (t : respects root α) (b : Binary root)
    (v : Built false β π' p' s Q A₁) (w : respects root β) (k : α.zone = β.zone) :
    ∃ Y, Pick β Y ∧ Z.Perm Y := by
  obtain ⟨Y,a,j⟩ := take_pairs w (Z:=Z)
    (fun _ _ e => ⟨fun m => pick_contains h t b u m e,
      fun m => pick_contains h t b u m e.symm⟩)
  refine ⟨Y,a,(List.perm_ext_iff_of_nodup (h.distinct u) (v.distinct a)).mpr ?_⟩
  intro i
  rw [j,← k]
  exact ⟨fun l => ⟨u.belongs i l,l⟩,And.right⟩

theorem idle_test (j : Fin n) (h : Alt K) :
    tested (Pane.link a (part a j) h) (axis F j) v E = sample2 (axis F j) v E := by
  have r : Pane.link a (part a j) h = Radius.extra j 0 0 := by
    apply Contacts.physical_unique
    rw [extra_mat]
    ext i k
    change (Pane.link a (part a j) h).val (axis F i) (axis F k) = _
    rw [Pane.entry,axis_dot,Matrix.mulVec,dot_axis,Pane.core_apply]
    simp [biv,lateRow,vecMulVec,Middle.outside,part]
    split_ifs <;> grind
  rw [r,extra_test]

def slack (π init : Fin n → ℤ) (L : Set (Fin n)) :=
  8 * ((L.toFinset.filter fun i => π i ≠ init i).card:ℤ)

theorem cheap (u : ∀ i, init i ≤ π i + 8)
    (h : Z.Nodup) (w : ∀ i ∈ Z, i ∈ L) :
    weight init Z ≤ weight π Z + slack π init L := by
  let X := Z.toFinset.filter fun i => π i ≠ init i
  have g : X.card ≤ (L.toFinset.filter fun i => π i ≠ init i).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ fun i e =>
      Set.mem_toFinset.mpr (w i (List.mem_toFinset.mp e)))
  have d : weight init Z - weight π Z ≤ (∑ _ ∈ X, (8:ℤ)) := by
    rw [weight,weight,← List.sum_toFinset _ h,← List.sum_toFinset _ h,← sum_sub_distrib]
    unfold X
    rw [sum_filter]
    apply sum_le_sum
    intro i _
    have := u i
    split <;> omega
  rw [sum_const,nsmul_eq_mul] at d
  unfold slack
  omega

end NR15.Sameness
