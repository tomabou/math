import NR15.Probes.Debit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}


structure Final (M : Model R V A) (q : Atlas R V A) (rep : ℕ → ℕ) : Prop where
  prev : ∀ i ∈ V, q.key (M.old i) = q.key i
  part : DP.Partition V q.key rep
  head : Heads V rep

namespace Final
variable (h : Final M q rep)
include h

theorem classes : Classes R V A rep := q.cuts.classes M.dag h.part h.head

theorem coarse : Coarsens V M.old rep := by
  intro i a j b c
  exact (h.part _ a _ b).mp (by rw [← h.prev i a,← h.prev j b,c])

theorem subset (β : Bool) :
    activeSet M rep β ⊆ old M β :=
  fun _ z => mem_colored.mpr ⟨h.coarse.sub M.heads h.head (mem_colored.mp z).1,
    (mem_colored.mp z).2⟩

theorem distinct_keys : Set.InjOn q.key (leaders V rep) := by
  intro i y j t e₀
  obtain ⟨a,b⟩ := h.head.leaders_iff.mp y
  obtain ⟨c,d⟩ := h.head.leaders_iff.mp t
  exact b.symm.trans (((h.part _ a _ c).mp e₀).trans d)

theorem count (D : Level M) (G H : Finset ℕ) (β : Bool) :
    (charges D G H q β).card + 2*(activeSet M rep β ∩ H).card ≤
      2*(old M β).card + 2*(extra M G β).card := by
  let K := activeSet M rep β ∩ H
  let U := paidSet D G H q β
  let X := old M β
  let E := extra M G β
  have small : U ⊆ X := fun _ v => (paid_iff.mp v).1
  have now : K ⊆ X := inter_subset_left.trans (h.subset β)
  have inc : K ⊆ leaders V rep := fun _ v => (mem_colored.mp (mem_inter.mp v).1).1
  have inj : Set.InjOn q.key (U ∩ K : Finset ℕ) := h.distinct_keys.mono
    (show (↑(U ∩ K : Finset ℕ) : Set ℕ) ⊆ ↑(leaders V rep) from
      fun _ y => inc (mem_inter.mp y).2)
  have cover : (U ∩ K).image q.key ⊆
      ((X \ K).image q.key ∪ E.image (q.key ∘ D.key)) := by
    intro x a
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨m,u₀⟩ := mem_inter.mp hi
    have v := (paid_iff.mp m).2
    obtain ⟨w,y⟩ := h.head.leaders_iff.mp (inc u₀)
    rcases v with z|⟨j,t,l,e₀⟩|⟨j,t,l,e₀⟩|⟨j,t,e₀⟩
    · exact False.elim (z (mem_inter.mp u₀).2)
    · have e₁ := ((h.part _ t _ w).mp e₀).trans y
      exact False.elim (l.not_ge (e₁ ▸ h.head.low _ t))
    · have no : j ∉ K := fun a => l (h.distinct_keys (inc a) (inc u₀) e₀)
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨t,no⟩,e₀⟩)
    exact mem_union_right _ (mem_image.mpr ⟨j,t,e₀⟩)
  have a := (card_le_card cover).trans (card_union_le ..)
  rw [card_image_of_injOn inj] at a
  have b : ((X \ K).image q.key).card ≤ (X \ K).card := card_image_le
  have c : (E.image (q.key ∘ D.key)).card ≤ E.card := card_image_le
  have d := card_sdiff_add_card_eq_card now
  have f := subset_spent small now (Subset.refl _)
  have g := card_union_le U E
  change (U ∪ E).card + 2*K.card ≤ 2*X.card + 2*E.card
  omega

end Final

end Wire
end NR15.WP
