import NR15.Labels.Basis
import NR15.Labels.Lists
import NR15.Root.Observation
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

theorem positive (f : NR53.Feasible A w L J S) (u : Root.NoNeutral A w L J S)
    (v : BaseForm A J S a M) (g : X.Perm (a.order U))
    (d : X ≠ []) (b : Height.Feasible M X) :
    0 < ∑ i ∈ U, pairFee J w i := by
  have r := (closed v g).mp b
  have l := f.fixed r
  rw [fee_sum]
  by_contra! h
  have y := u _ ⟨r,Subset.refl _,by unfold NR53.slack potential; omega⟩
  have t := stable g d
  apply t
  have e := congrArg (fun z => J ∆ z) y
  change U = ⊥
  simpa only [symmDiff_symmDiff_cancel_left,symmDiff_self] using e

theorem negate (k : Fin p) (e : k ∈ J ∆ K) : pairFee K w k = -pairFee J w k := by
  simp only [Finset.mem_symmDiff] at e
  unfold pairFee;split_ifs <;> first | omega | tauto

theorem strict (f : NR53.Feasible A w L J S) (u : Root.NoNeutral A w L J S)
    (v : BaseForm A J S a M) (d : Aligned a α) (e : Built b α π q s P B)
    (r : ∀ V, weight ρ (a.order V) = ∑ i ∈ V, pairFee K w i)
    (x : X.Perm (a.order (J ∆ K))) : Height.Unique α M ρ X := by
  intro Y m h g z
  obtain ⟨U,y⟩ := select d e m
  have j := positive f u v y h z
  have t := subset y x g
  rw [show weight ρ Y = _ from (y.map ρ).sum_eq.trans (r U), sum_congr rfl (fun i b => negate (w:=w) i (t b)),sum_neg_distrib]
  omega


end NR15.Labels
