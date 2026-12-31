import NR53.MerlinLengthAll
import NR53.WideLabSurveyResult
import NR53.WideLabShortThin

/-! Every real or virtual tag contributes at most two visible axes. This counts only the chosen tags. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
open NR53.Branched.Rescan.Period
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
variable {J : Finset (Fin x.width)} {δ : ℝ}
open Rescan.Period.Mark Ordinary Recovery.Extract Substitute.Pool
variable {I : Type*} {T : I → ℝ} {m n : ℕ} {d : Addr} {l : Answer}
  {v : Recovery.Extract.Readout F} {e : ↥(chosen n l.2) → Fin x.width}
open Wedge.Recover
variable {U G : Type} {D : Skew.Family F (Fin x.width) U} {R : Hubs D G} {S : Set G}
  {t₁ : Rescan.Period.Palette x.width m} {k : ℕ} {task : NR53.Interval.Request F}
  {Q : G → Tagged F (Fin x.width) (Fin (m+x.width))} {σ : Fin x.width → ℤ}
variable {r₀ : ℕ} {L : Selection r₀} {a : Layout m L x.width}
variable {M : Mem (Pile F)} {D₁ r₁ U₁ : ℕ}

theorem point_count {u m : ℕ} {Z : List (Fin u)} {d : Route} {L : Selection (m+u)}
    (h : Z.Nodup) (p : ∀ i ∈ Z, i ∈ chosenAxes (atoms m u d) L) :
    Z.length ≤ 2*L.card := by
  have j : Z.toFinset.image Fin.val ⊆
      (L.image fun k => Mark.left d k.val) ∪ (L.image fun k => Mark.right d k.val) := by
    intro i e
    obtain ⟨z,w,rfl⟩ := mem_image.mp e
    obtain ⟨k,t,g⟩ := p z (List.mem_toFinset.mp w)
    rcases g with a|a
    · exact mem_union_left _ (mem_image.mpr ⟨k,t,a⟩)
    exact mem_union_right _ (mem_image.mpr ⟨k,t,a⟩)
  have b := (card_le_card j).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  rwa [card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup h,
    ← two_mul] at b

/-! At least two removed singletons suffice for launching the small physical update. Keep the actual list and all of its eligibility checks. -/
theorem Requesting.allowed (a : Requesting x r c root ρ π p s P₀ A₀ A Δ J)
    (g : Stock x s M D₁ r₁ U₁)
    (two : 2 ≤ (Rescan.Period.singles J).length) :
    Allowed x M r₁ U₁ ∧ ∃ Z, Exactly Δ c.zone Z ∧
      (Z ++ Rescan.Period.singles J).Nodup ∧ Eligible x M D₁ Z := by
  obtain ⟨w,b,t,y,h,e,v,z⟩ := a.chosen
  obtain ⟨u,_,_,Z,_,_,_,_,_,_,_,_,_,_,_,_,l,_,_,_,_,f⟩ :=
    a.ready.lower g two a.scope h e v z
  exact ⟨u,Z,l.reversal.mask z,l.reversal.nodup,f⟩

/-! Measure the exact physical pivot list from selected real and virtual labels and the deleted singletons. -/
theorem Requesting.pivots (a : Requesting x r c root ρ π p s P₀ A₀ A (chosenSet x m d v) J)
    (g : Stock x s M D₁ r₁ U₁)
    (two : 2 ≤ (Rescan.Period.singles J).length) :
    Allowed x M r₁ U₁ ∧ ∃ Z, Eligible x M D₁ Z ∧
      (Flip.build x.flipArg).2.1.1 = Z.length + (Rescan.Period.singles J).length ∧
      Z.length ≤ 2 * usedLabels (m+x.width) v.1 := by
  obtain ⟨h,Z,k,t,f⟩ := a.allowed g two
  exact ⟨h,Z,f,a.ready.pivots k t,
    point_count (d:=route m x.width d x.owner) (m:=m) (List.Nodup.of_append_left t)
      (fun i w => ((k i).mp w).2)⟩

end NR53.Branched.UpperFile.Wave
