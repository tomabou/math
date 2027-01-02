import NR15.Tier.KcEntry
import NR53.PriceTest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}

open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
open Matrix Skew
open scoped Classical
variable {h : Plan u.1.1 u} {L : Set (Fin u.1.1)} {part : Rescan.Period.Partition u.1.1}
  {P : FamilyOut F (Fin u.1.1)}
  {A₀ : Wedge.Ext F (Fin u.1.1 → F) ≃ₗ[F] Wedge.Ext F (Fin u.1.1 → F)}
  {Θ : Fin u.1.1 → Tagged F (Fin u.1.1) (Fin u.1.1)}
  {d₀ : Fin u.1.1 → Option (Fin u.1.2.1)}
  {A : Form F (Fin u.1.1 → F)} {f : Fin u.1.1 → ℤ}

variable {α : Wedge.Spin.Structure (Fin u.1.1)} {root : Fin u.1.1 → Fin u.1.1}


def visible (L : Set (Fin n)) (bits : Fin n → Bool) :=
  Finset.univ.filter fun i => i ∉ L ∧ bits i = true

theorem visible_spec {L : Set (Fin n)} {bits : Fin n → Bool} {i : Fin n} :
    i ∈ visible L bits ↔ i ∉ L ∧ bits i = true := by simp [visible]

def labels (n : ℕ) (y : Packing.Choice) := Substitute.Pool.chosen n y.2.2

structure Verdict (L : Set (Fin n)) (bits : Fin n → Bool)
    (P : FamilyOut F (Fin n)) (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (f : Fin n → ℤ) (A : Form F (Fin n → F)) (y : Packing.Choice) : Prop where
  success : y.1 = true → ∃ (W : List (Fin n)), W.Nodup ∧ W.length = 2 ∧
    (∀ i ∈ W, i ∉ L ∧ bits i = true) ∧ (∀ i : Fin n, y.2.1 i.val = true ↔ i ∈ W) ∧
    ∃ w b x z, P w b x z ∧ w + weight f W = 0 ∧
      vac (A.C (term F W.reverse * x)) ≠ 0 ∧ Chose (↑(labels n y)) L A₀ x ∧
      (↑(labels n y) : Set (Fin n)) ⊆ L
  failure : y.1 ≠ true → ∀ Z, Z ⊆ visible L bits → Z.Nonempty →
    ¬ ∃ z ∈ tightSet P, testAxes (exactForm f A) Z z ≠ 0

theorem visible_eq (m : Away u 0 u.1.2.1 Lᶜ)
    (d : Displays u live L) (k : Plan u.1.1 u)
    (external : ∀ i ∉ L, color u i = true → mark u 0 i ≠ i.val) :
    (stock u live).board.available = visible L (color u) := by
  let b := stock u live
  ext i
  change i ∈ b.board.available ↔ _
  erw [Packing.Board.available,mem_filter,visible_spec]
  have e := b.board_read i
  simp only [mem_univ,true_and]
  change ((!b.board.live i.val && !decide (b.board.owner i.val = i.val)) &&
    b.board.row i.val) = true ↔ _ ∧ _
  rw [e.1,e.2.1,e.2.2]
  change ((!live i.val && !decide (mark u u.1.2.1 i = i.val)) &&
    color u i) = true ↔ _ ∧ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    decide_eq_true_eq]
  erw [d]
  exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q =>
    ⟨⟨q.1,by erw [(m.keep k (a:=i) q.1).1];exact external i q.1 q.2⟩,q.2⟩⟩

theorem labels_read (n : ℕ) (y : Packing.Choice) (i : Fin n) :
    y.2.2 i.val = true ↔ i ∈ labels n y := by
  simp [labels,Substitute.Pool.chosen]

theorem labels_eq (n : ℕ) (y : Packing.Choice) :
    footprint Eq (labels n y) = (↑(labels n y) : Set (Fin n)) := by
  ext i
  simp [footprint]

namespace Context
variable {y : Packing.Choice} (c : Context h u.1.2.1 part L P A₀ Θ d₀)
include c

theorem accept (m : Away u 0 u.1.2.1 Lᶜ)
    (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (d : Displays u live L)
    (external : ∀ i ∉ L, color u i = true → mark u 0 i ≠ i.val)
    (a : Packing.Accepted (stock u live).board (ports part f A) (part.active L)
      f (voice u) A (fun j : part.Tops => Θ j.val) (payline u 0) y) :
    Verdict L (color u) P A₀ f A y := by
  have e := visible_eq m d h external
  constructor
  · intro b
    obtain ⟨Z₀,t,k,r,_,x,z,l,nz⟩ := a.1 b
    let Z : Finset (Fin u.1.1) := Z₀
    have k₁ : Z.card = 2 := k
    obtain ⟨q,X,g⟩ := c.glued.sound l
    have b₁ : Origin L (↑(labels u.1.1 y)) A₀ x X := by
      rw [← labels_eq]
      exact g
    have b₂ : (↑(labels u.1.1 y) : Set (Fin u.1.1)) ⊆ L :=
      fun i t => b₁.inside i ((b₁.labels i).mpr t)
    refine ⟨Z.toList.reverse,(List.nodup_reverse.mpr (nodup_toList Z)),?_,?_,?_,_,_,x,z,q,?_,?_,?_,b₂⟩
    · rw [List.length_reverse,length_toList,k₁]
    · intro i b
      rw [List.mem_reverse,mem_toList] at b
      have k := t b
      erw [e] at k
      exact visible_spec.mp k
    · intro i
      rw [List.mem_reverse,mem_toList]
      exact r i
    · erw [sum_weight _ _ (List.nodup_reverse.mpr (nodup_toList Z)),List.toFinset_reverse,toList_toFinset]
      exact neg_add_cancel _
    · rw [List.reverse_reverse]
      exact nz
    refine ⟨X,b₁.nodup,fun i => ?_,b₁.equation⟩
    exact (b₁.labels i).trans ⟨fun v => ⟨b₂ v,v⟩,And.right⟩
  rintro b Z t k ⟨z,v,nz⟩
  apply a.2 b Z (e.symm ▸ t) k
  apply Wedge.realizes _ nz
  have r : Matches u u.1.2.1 L f (voice u) := fun i _ => ⟨congrFun p _,rfl⟩
  erw [c.span r A]
  exact Submodule.subset_span v

end Context
end NR53.Recovery.Mid.Fir
