import Rank2.Forest.Plan
import Rank2.Forest.Retries

/-! Joining the certificate and potential arguments for an accepted turn. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Plan
open Internal Charge
open scoped Classical

variable {m : ℕ} {I J K : Type} [Field K] {F : Atlas m I}
    {C : Mid m K} {b : Right m K} {R : Matrix (Line m) J K}
    {P : Plan F} {ok : P.Roots → Bool}

theorem Legal.same_tree (h : P.Legal) {r : P.Roots} {i : I}
    (he : F.set i = P.area r) : P.tree r = (he ▸ F.tree i) := by
  have hx : ∃ j, F.set j = P.area r := ⟨i,he⟩
  have hx' : hx.choose = i := by
    apply h.old.unique _ (F.tree i).mem
    rw [hx.choose_spec,← he]
    exact (F.tree i).mem
  unfold tree preserve
  rw [dite_eq_left hx]
  have castEq (a j : I) (e : a = j) (h₁ : F.set a = P.area r) (h₂ : F.set j = P.area r) :
      (h₁ ▸ F.tree a : Tree (P.area r)) = (h₂ ▸ F.tree j) := by subst j; rfl
  exact castEq _ _ hx' _ _

theorem Sound.selected (h : P.Sound C b R ok) (r : (P.build b ok).Chosen) :
    Screen ((P.build b ok).set r) C b R := by
  have hr : P.select ok r = true := r.property
  simp only [select,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact (h.screen r hr.2).mp hr.1

/-- All previously excluded trees and all newly processed trees have
either a permanent certificate or an external witness. Earlier jobs
may be included even when their request was made in a previous retry. -/
structure Processed (P : Plan F) (frozen : Support m) (jobs internal : I → Bool) : Prop where
  fresh : Clear F frozen
  inside : Inside frozen F.active
  assigned : ∀ i, jobs i = true → F.selected i = true
  internal : ∀ i, internal i = true → jobs i = true ∧ P.locked i = true
  old : ∀ i v, frozen v = true → F.set i v = true → P.locked i = true
  request : ∀ i, F.selected i = false ∨ jobs i = true →
    P.locked i = true ∨ ∃ u v, P.outer i = some (u,v)

variable {jobs internal : I → Bool} {frozen : Support m}

theorem Processed.keep (h : P.Processed frozen jobs internal) (hl : P.Legal)
    (ok : P.Roots → Bool) (i : I)
    (he : F.set i = P.area (hl.home i)) (hs : P.select ok (hl.home i) = true) :
    F.selected i = true ∧ jobs i = false := by
  have hn : ¬(F.selected i = false ∨ jobs i = true) := by
    intro ha
    rcases h.request i ha with hb|⟨u,v,hb⟩
    · rw [hl.locked hb ok] at hs
      contradiction
    · rw [hl.outside hb he ok] at hs
      contradiction
  simpa using hn

variable [Fintype I]

theorem Processed.clear (h : P.Processed frozen jobs internal)
    (hl : P.Legal) (b : Right m K) (ok : P.Roots → Bool) :
    Clear (P.build b ok) (freeze F frozen internal) :=
  (hl.carries b ok).clear internal h.inside
    (fun i v hv hi => hl.locked (h.old i v hv hi) ok)
    (fun i hi => hl.locked (h.internal i hi).2 ok)

theorem Processed.transition (h : P.Processed frozen jobs internal)
    (hl : P.Legal) (b : Right m K) (ok : P.Roots → Bool) :
    Transition (hl.old.counts frozen)
      ((hl.carries b ok).new.counts (freeze F frozen internal))
      (Fintype.card (Added F.active P.active))
      (Fintype.card I + Fintype.card (Added F.active P.active) - Fintype.card P.Roots)
      (number jobs) (mass F internal) :=
  (hl.carries b ok).progress jobs h.assigned (h.keep hl ok)
    (freeze_mass hl.old internal h.fresh (fun i hi => h.assigned i (h.internal i hi).1))

end Rank2.Forest.Plan
