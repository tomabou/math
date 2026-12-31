import NR53.NameMatch

/-! Each consumed singleton contributes one gate. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {Q : Finset (Fin p ⊕ ↥S)}

namespace Describes
variable (u : Describes J K S T Q)

def aux (i : ↥(S \ T)) : Ports Q :=
  (⟨.inr ⟨i.val,(mem_sdiff.mp i.property).1⟩,(u.unit _).mpr i.property⟩,true)

include u

theorem aux_inj : Function.Injective u.aux := by
  intro i j h
  have e := congrArg (fun x : Ports Q => x.1.val) h
  simp [aux] at e
  exact e

theorem aux_range (l : Ports Q) : l ∈ univ.image u.aux ↔ flagged Q l := by
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨rfl,_,rfl⟩
  · rcases l with ⟨⟨j|j,t⟩,b⟩
    · simp [flagged,dummy,label]
    · intro h
      have e : b = true := h.1
      subst b
      exact ⟨⟨j.val,(u.unit j).mp t⟩,mem_univ _,rfl⟩

theorem two : (S \ T).card = 2 ↔
    ∃ i j, i ≠ j ∧ ∀ l, flagged Q l ↔ l = i ∨ l = j := by
  have e : (univ.image u.aux).card = (S \ T).card := by
    rw [card_image_of_injective _ u.aux_inj,card_univ,Fintype.card_coe]
  rw [← e,card_eq_two]
  constructor
  · rintro ⟨i,j,v,h⟩
    exact ⟨i,j,v,fun l => by rw [← u.aux_range,h,mem_insert,mem_singleton]⟩
  · rintro ⟨i,j,v,h⟩
    exact ⟨i,j,v,by ext l; rw [u.aux_range,h,mem_insert,mem_singleton]⟩

end Describes

/-! The conditions needed of an array layout are local. They
involve one endpoint, or one basic row and one nonbasic column. -/
section
variable {I H : Type} [Fintype I] [DecidableEq I]
  {D : Family F I (Name p S)} {R : Hubs D H} {place : End p S → I} {g : I → Prop}

structure Physical (A : Mat F r p) (e : LocalAxes J S ≃ Fin r)
    (R : Hubs D H) (place : End p S → I) (g : I → Prop) : Prop where
  inj : Function.Injective place
  lab : ∀ Q x, R.port Q x = place (label Q x)
  mask : ∀ x, g (place x) ↔ dummy x
  isolated : AllGates D g
  rows : ∀ i k : LocalAxes J S, D.B (place (rowEnd p i)) (place (rowEnd p k)) = 0
  cols : ∀ i j, i ∉ J → j ∉ J → ∀ b d, D.B (place (realName i b)) (place (realName j d)) = 0
  rect : ∀ l : LocalAxes J S, ∀ i, i ∉ J → ∀ b,
    D.B (place (rowEnd p l)) (place (realName i b)) = chart A e (e l) (i,b)

namespace Physical
variable (w : Physical A e R place g)
include w

theorem sub (K : Selection p) (T : Selection r) :
    D.B.submatrix (place ∘ names J K S T) (place ∘ names J K S T) =
      biForm (minor A e K T) := by
  ext (i|i) (k|k)
  · exact w.rows _ _
  · exact w.rect _ _ (mem_sdiff.mp k.1.property).2 _
  · rw [submatrix_apply,D.form.entry]
    exact congrArg Neg.neg (w.rect _ _ (mem_sdiff.mp i.1.property).2 _)
  · exact w.cols _ _ (mem_sdiff.mp i.1.property).2 (mem_sdiff.mp k.1.property).2 _ _

theorem aux_flag (Q : Finset (Name p S)) :
    g ∘ R.port Q = flagged Q := by
  ext l
  exact (show g (R.port Q l) ↔ dummy (label Q l) by rw [w.lab,w.mask])

theorem regular (h : Completed A J S) (u : Describes J K S T Q) :
    AwayKernel (D.B.submatrix (R.port Q) (R.port Q)) (g ∘ R.port Q) ↔
    Completed A K T := by
  classical
  have a : IsolatedRows (D.B.submatrix (R.port Q) (R.port Q)) (flagged Q) := by
    rw [← w.aux_flag]; exact fun _ v _ => w.isolated.silent _ v _
  obtain ⟨d,t⟩ := u.match_ends
  rw [w.aux_flag,away_iff a,submatrix_submatrix,← regular_iff_completed h e K u.fewer,← w.sub]
  exact relabel _ _ _ d (fun i => by
    simp only [Function.comp_apply,w.lab]
    exact congrArg place (t i))

theorem detects (h : Completed A J S) (u : Describes J K S T Q) :
    TwoGates R g Q ↔ Augment A J S K T := by
  have m : Function.Injective (R.port Q) := by
    rw [show R.port Q = place ∘ label Q from funext (w.lab Q)]
    exact w.inj.comp (label_inj Q)
  rw [TwoGates,w.regular h u,Augment,and_iff_right u.fewer,u.two]
  refine and_congr_right fun _ => ?_
  have a (l : Ports Q) : g (R.port Q l) ↔ flagged Q l :=
    Iff.of_eq (congrFun (w.aux_flag Q) l)
  simp only [a,Ne,m.eq_iff]

end Physical

end

end NR53.Ordinary
