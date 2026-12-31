import NR53.BindPages
import NR53.HistoryAdvance
import NR53.SurveyStay

/-! Every stripe is an exact paid archive of the old price, old owner, and new incident axes. The recovered pointer of an old child comes from its old hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Skew Skew.Hubs
open scoped Classical
variable {n : ℕ} {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {i j pin : Fin n} {k : H} {x : Bind F}
namespace Bind
variable (d : Survey.Matches x.1 R S pin γ (fun k => (x.slot (R.hub k).val).head.1))

section

include d

theorem belongs (i : Fin n) : i.val < x.1.extent := i.isLt.trans_eq d.len.symm

theorem at_slot (i : Fin n) :
    x.slots i.val = x.change x.tables i.val :=
  tab_in _ _ (belongs d i)

theorem at_source (i : Fin n) :
    x.source i.val = x.slot (R.hub (R.ofAxis i)).val := by
  rw [source,d.old_at]

theorem at_card (i : Fin n) :
    x.cards pin.val i.val = x.tag (decide (R.ofAxis i ∈ S)) i.val := by
  rw [cards,stripe_at]
  by_cases e : R.ofAxis i ∈ S
  · rw [ite_eq_left ⟨belongs d i,(d.new_at _).mpr e⟩,decide_eq_true e]
  rw [ite_eq_right (fun p => e ((d.new_at _).mp p.2)),base,tab_in _ _ (belongs d i),
    decide_eq_false e]

theorem archive (sl : Slim R γ) (v : Function.Injective R.tip) :
    Archive R S (Front.evalAt n x.2.2.2.1) γ (x.cards pin.val) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,sl,v⟩
  · rw [at_card d]
    exact d.old_at i
  · rw [at_card d]
    exact decide_eq_true_iff
  · rw [at_card d]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (d.color _).symm)
  · rw [costAt,at_card d]; rfl

theorem weights (i : Fin n) :
    x.coeff i.val = Front.rawNorm x.2.2.1 i.val :=
  tab_in _ _ (belongs d i)

theorem former (i : Fin n) : x.heads i.val = (x.slot i.val).head :=
  tab_in _ _ (belongs d i)

theorem new_links (s : x.1.stays pin.val ≠ true) (j : H) :
    x.links x.heads pin.val (R.hub j).val = (x.slot (R.hub j).val).head := by
  rw [links,ite_eq_right s,former d]

theorem continuing (s : x.1.stays pin.val = true) (v : R.hub k = pin) :
    x.links x.heads pin.val pin.val = (x.slot (R.hub k).val).root ∧
      ∀ j, j ≠ k → x.links x.heads pin.val (R.hub j).val = (x.slot (R.hub j).val).head := by
  rw [links,ite_eq_left s]
  refine ⟨by rw [store_same,v],fun j e => ?_⟩
  have u : (R.hub j).val ≠ pin.val := by
    intro h
    exact e ((R.own j).symm.trans ((congrArg R.ofAxis ((Fin.ext h).trans v.symm)).trans (R.own _)))
  rw [store_other _ _ u,former d]

end

/-! Every axis selects the first page on which it was introduced into the current class, and subsequent extensions leave that selection unchanged. -/
section

include d

theorem update (u : R.hub k = pin) :
    Stored.Update (x.slot (R.hub k).val) (x.idx pin.val)
      {i | R.ofAxis i = k} {i | R.ofAxis i ∈ S} (x.tables pin.val) := by
  intro i v
  have h := (d.new_at i).mpr v
  have e : x.1.old i.val = pin.val ↔ R.ofAxis i = k := by
    rw [d.old_at,← u,Fin.val_inj]
    exact ⟨fun t => (R.own _).symm.trans ((congrArg R.ofAxis t).trans (R.own _)),
      fun t => congrArg _ t⟩
  rw [tables,stripe_at,ite_eq_left ⟨belongs d i,h⟩,chosen]
  simp only [h,e,Set.mem_ofPred_eq,u,ne_eq]

theorem touched (v : R.ofAxis pin ∈ S) {M : Finset (Fin n)}
    (m : ∀ i, γ i = true ↔ i ∈ M) :
    x.1.stays pin.val = true ↔ R.hub (R.ofAxis pin) = pin ∧
      (x.slot (R.hub (R.ofAxis pin)).val).head.1 = true ∧
      (point R γ (R.ofAxis pin)).1 ∩ M = (rangeOf R S γ pin).1 ∩ M :=
  Survey.kept d m v

end

end Bind

end NR53.Packing
