import Rank2.Forest.StandRun
import Rank2.Meso.Related

/-! Layout of the auxiliary strips. For each frame only the rows of
its own component are stored, and only the real columns of its basis
and the corresponding projection representatives are required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Canvas
open Internal Space Matrix Meso.Cache
open scoped Classical

variable {m p : ℕ} {I T : Type} [Fintype I] [Fintype T]
    {A A' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {B D : Support m} {S W : Finset (Line m)}
    {l : Stands A Y e} {u : Stands A' Z (Sum.elim e q)} {r : Renovate Y Z e q}

abbrev Site (m : ℕ) := Line m × Line m

def lines (B : Support m) := Finset.univ.filter fun i : Line m => B i.1

theorem in_lines {i : Line m} : i ∈ lines B ↔ B i.1 = true := by simp [lines]

theorem lines_card (B : Support m) : (lines B).card = 2*count B := by
  let f : (↥(lines B)) ≃ Fin 2 × {v // B v = true} :=
    ⟨fun i => (i.val.2,⟨i.val.1,in_lines.mp i.property⟩),
      fun i => ⟨(i.2.val,i.1),in_lines.mpr i.2.property⟩,
      fun i => rfl,fun i => rfl⟩
  have h := Fintype.card_congr f
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype] at h
  exact h

theorem lines_diff (B D : Support m) :
    (lines D \ lines B).card ≤ 2*Fintype.card (Charge.Added B D) := by
  let f : ↥(lines D \ lines B) → Fin 2 × Charge.Added B D := fun i =>
    (i.val.2,⟨i.val.1,Bool.eq_false_iff.mpr fun h =>
      (Finset.mem_sdiff.mp i.property).2 (in_lines.mpr h),
        in_lines.mp (Finset.mem_sdiff.mp i.property).1⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨i,k⟩,_⟩ ⟨⟨j,t⟩,_⟩ he
    have h₁ : k = t := congrArg Prod.fst he
    have h₂ : i = j := congrArg (fun x => x.2.val) he
    subst j t
    rfl
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

def rectangle (B : Support m) (S : Finset (Line m)) : Finset (Site m) := lines B ×ˢ S

theorem rect_card (B : Support m) (S : Finset (Line m)) :
    (rectangle B S).card = 2*count B*S.card := by
  rw [rectangle,Finset.card_product,lines_card]

theorem rect_diff (B D : Support m) (S W : Finset (Line m)) :
    (rectangle D W \ rectangle B S).card ≤
    2*Fintype.card (Charge.Added B D)*W.card + 2*count D*(W \ S).card := by
  have hs : rectangle D W \ rectangle B S ⊆
      ((lines D \ lines B) ×ˢ W) ∪ rectangle D (W \ S) := by
    intro i hi
    obtain ⟨hi,hB⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hD,hW⟩ := Finset.mem_product.mp hi
    by_cases he : i.1 ∈ lines B
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨hD,Finset.mem_sdiff.mpr ⟨hW,fun hk => hB (Finset.mem_product.mpr ⟨he,hk⟩)⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hD,he⟩,hW⟩)
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_union_le ..).trans
  rw [Finset.card_product,rect_card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (lines_diff B D)) _

def requested (l : Stands A Y e) (i : Option Y.nodes) :=
  needs Y (Frame.columns (Stands.readAt l i).labels)

def region (l : Stands A Y e) (i : Option Y.nodes) : Finset (Site m) :=
  rectangle (Y.portion i) (requested l i)

@[simp] theorem region_none (l : Stands A Y e) : region l none = ∅ := by
  simp [region,rectangle,lines,Memory.portion]

theorem requested_card (l : Stands A Y e) (i : Y.nodes) :
    (requested l (some i)).card ≤ 2*Fintype.card (Slots (Y.forest.set i) e) :=
  (needs_card ..).trans (Nat.mul_le_mul_left _ (Frame.columns_count _))

theorem requested_total (l : Stands A Y e) :
    (∑ i, (requested l (some i)).card) ≤ 2*Fintype.card I := by
  apply (Finset.sum_le_sum (fun i _ => requested_card l i)).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (total_bound _ _ Y.cover.apart)

end Rank2.Forest.Canvas
