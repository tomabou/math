import NR15.Port.Muffle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}
open NR15.Root.Weave NR53.Repair.Actual.Middle.Veil.Release
open NR53.Branched.Restitch NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Skew

variable [NeZero n]

/-- The no-change pass through the retained archive will see no exchanged
axes.  The top form is evaluated only on the active axes. -/
structure Preview (M : Mat F m p) (w : Fin p → ℤ) (L : Prices m h) (J : Selection p)
    (S : Selection m) (e : Reprice.Task (Ordinary.Name p S) n)
    (d : ℕ) (Y : Restart.Labels) (y : Tableau F) (κ : Replace.Packet F)
    (τ : Fin n → ℤ) (α : Spin.Structure (Fin n)) (P : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (A : Form F (Fin n → F)) : Prop where
  first : InOrder e y τ κ α P A₀ A
  identified : Identified Y e
  holds : ∃ v l, Holds M w L J S (layout e) d v l y
  low : ∀ i, leafBits n y i = true → i.val < d
  singles : ∀ j, leafBits n y (Units e j) = true
  compact : Bands.Compact n y.1.2.1 κ
  short : Coat.Short (leafBits n y) κ
  wide : Wide n κ
  pad : Padded n κ

def shelf (n d : ℕ) (Y : Restart.Labels) (y : Tableau F) (κ : Replace.Packet F) : Shelf F :=
  ((quiet n d Y.tags.2.2.2 y,(renew n κ y.2).refreshed),localIndex Y,fun _ => false)

def scroll (n d : ℕ) (Y : Restart.Labels) (y : Tableau F) (κ : Replace.Packet F) : Scroller F :=
  (shelf n d Y y κ,(shortOutput (idle n y κ)).2)

namespace Preview
variable (g : Preview M w L J S e d Y y κ τ α P A₀ A)
include g

theorem rates : Rates (layout e) J w L (leafFees n y) := by
  obtain ⟨_,_,u⟩ := g.holds
  exact u.cost

theorem base : BaseForm M J S (layout e) (readable n y) := by
  obtain ⟨_,_,a⟩ := g.holds
  obtain ⟨C,s,u,v,_⟩ := a.form
  rwa [same_board v]

theorem wave :
    Wave.Ready (examine n y κ Y) false (raw α) (Own e) id (leafFees n y) τ (leafBits n y)
      P A₀ A ∅ [] := by
  obtain ⟨_,_,a⟩ := g.holds
  exact g.first.exam g.identified a

theorem friends : Partners (raw α).zone := by
  rw [raw_zone,g.first.zone]
  exact partners e

theorem seats : Seats e S (raw α) (color e (leafBits n y)) := by
  refine ⟨Subset.rfl,g.first.space.cover,fun j => iff_of_true ?_ j.property,?_⟩
  · rw [color_eq (unit_active _ _),g.singles]
  intro j
  exact ite_eq_left (show dummyRow e (gate e j) from ⟨_,rfl⟩)

theorem active_eq : remaining (raw α) (color e (leafBits n y)) = active e := by
  ext i
  change i ∈ (raw α).zone ∨ color e (leafBits n y) i = true ↔ _
  rw [raw_zone,g.first.zone]
  refine ⟨fun v => v.elim (fun a => real_active e a) (fun a => (color_on e _ i a).1),fun f => ?_⟩
  by_cases t₀ : i ∈ realm e
  · exact .inl t₀
  obtain ⟨j,rfl|rfl⟩ := external t₀
  · exact .inr ((color_eq f).trans (g.singles j))
  · exact (f ⟨j,rfl⟩).elim

theorem clear (B : Form F (Fin n → F)) :
    Clear (raw α) (maskFee e (leafFees n y)) (color e (leafBits n y)) (mute e B) := by
  intro i h
  rw [g.active_eq] at h
  have u : dummyRow e i := Classical.byContradiction fun b => h b
  refine ⟨ite_eq_left u,?_⟩
  apply LinearMap.ext
  intro v
  change B.val (Wedge.mask F (active e) (axis F i)) (Wedge.mask F (active e) v) = _
  rw [mask_miss u,map_zero]
  rfl

end Preview


end NR15.Port
