import FastLDMI.Tier.Sectional.Product
import FastLDMI.Rebuild.Down

/-! # Restricting and combining the unknown alternating corrections -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r q' r' p s : I → ℤ} {l : ℤ}


theorem restrict_filter (a : Respects (price q) (price r) F)
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (w : ∀ i, ¬C i → q' i = r' i) :
    Respects (price q') (price r') (part (lift C) F) := by
  intro i j n
  by_cases t : lift C i
  · have y := (part_split _ _ n).mp t
    rw [part_here t y] at n
    rw [price_eq u t,price_eq v y]
    exact a n
  rw [part_out t] at n
  have y : i = j := by
    by_contra d
    exact n (by simp [one_apply,d])
  subst j
  exact (price_eq (C:=also C) w (by rw [lift_other]; exact t)).le

theorem Split.preserves (z : Split (lift C) (lift C) F) (a : Preserves q r F)
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (w : ∀ i, ¬C i → q' i = r' i) : Preserves q' r' (part (lift C) F) :=
  ⟨z.iso a.toIso,restrict_filter a.filtered u v w⟩

theorem Split.mod (z : Split (lift C) (lift C) F) (a : ModSlide q r F)
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (w : ∀ i, ¬C i → q' i = r' i) :
    ModSlide q' r' (part (lift C) F) := by
  have i := z.iso a.iso
  obtain ⟨Z,d,h⟩ := a
  have t := restrict_filter h.filtered u v w
  rw [part_mul_right z,part_any_slide] at t
  exact ⟨_,keep_alt C d,(slide_iso (keep_alt C d)).mul i,t⟩

theorem Split.local_filter (z : Split (lift C) (lift C) F)
    (a : Respects (price q') (price r') (part (lift C) F))
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    {i j : H I} (t : lift C i) (n : F i j ≠ 0) :
    price q i ≤ price r j := by
  rw [←price_eq u t,←price_eq v ((z n).mp t)]
  apply a
  rw [part_left z t]
  exact n

theorem Split.restore (z : Split (lift C) (lift C) F)
    (a : Respects (price q') (price r') (part (lift C) F))
    (b : Respects (price p) (price s) (part (lift (also C)) F))
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (u' : ∀ i, ¬C i → p i = q i) (v' : ∀ i, ¬C i → s i = r i) :
    Respects (price q) (price r) F := by
  intro i j n
  by_cases y : lift C i
  · exact z.local_filter a u v y n
  exact z.flip.local_filter b u' v' (by rw [lift_other]; exact y) n

theorem Split.combine (z : Split (lift C) (lift C) F) (h : Iso F)
    (a : ModSlide q' r' (part (lift C) F))
    (b : ModSlide p s (part (lift (also C)) F))
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (u' : ∀ i, ¬C i → p i = q i) (v' : ∀ i, ¬C i → s i = r i)
    (aoff : ∀ i, ¬C i → q' i = r' i) (boff : ∀ i, ¬also C i → p i = s i) :
    ModSlide q r F := by
  obtain ⟨X,x,d⟩ := a
  obtain ⟨Y,y,e⟩ := b
  have w := Frontier.alt_sum (keep_alt C x) (keep_alt (also C) y)
  refine ⟨_,w,(slide_iso w).mul h,?_⟩
  have t := (split_slide (split_merge C X Y)).mul z
  apply t.restore _ _ u v u' v'
  · rw [part_mul_right z,part_merge]
    have i := part_split (lift C) F
    rw [←part_within (lift C) F,←part_mul_right i]
    exact restrict_filter d.filtered (fun _ _ => rfl) (fun _ _ => rfl) aoff
  · rw [part_mul_right z.flip,other_merge]
    have i := part_split (lift (also C)) F
    rw [←part_within (lift (also C)) F,←part_mul_right i]
    exact restrict_filter e.filtered (fun _ _ => rfl) (fun _ _ => rfl) boff

end
end FastLDMI.Tier.Sectional
