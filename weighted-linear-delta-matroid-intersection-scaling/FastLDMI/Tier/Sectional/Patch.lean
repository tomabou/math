import FastLDMI.Tier.Sectional.Modify

/-!
# Local growth inside an unchanged exterior

The auxiliary component calculation uses the old price outside
the component on both sides. There the map is the identity, so
those prices can be discarded when the pieces are reassembled.
-/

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


theorem grow_inside (i : I) (l : ℤ) (q r : I → ℤ) (C : I → Prop) :
    ∀ j, C j → grow (extend C q r) i l j = raised C i l q j := by
  intro j y
  rw [raised,extend_eq y,grow,grow,extend_eq y]

theorem grow_away (u : C i) (v : C j) (l : ℤ) (q r : I → ℤ) :
    ∀ k, ¬C k → grow (extend C q r) i l k = grow r j l k := by
  intro k y
  have a : k ≠ i := by rintro rfl; contradiction
  have b : k ≠ j := by rintro rfl; contradiction
  rw [grow,grow,extend_ne y,if_neg a,if_neg b]

def Growth (C : I → Prop) (q : I → ℤ) (i : I) (r : I → ℤ) (j : I) (l : ℤ)
    (F : Polar.Change I K) :=
  ModAlong (extend C q r) i r j l (part (lift C) F)

theorem Split.patch (z : Split (lift C) (lift C) F) (u : C i) (v : C j)
    (g : Growth C q i r j l F) (b : ModSlide q r F) :
    ModSlide (raised C i l q) (raised C j l r) F := by
  have x : ModSlide (extend (also C) q r) r (part (lift (also C)) F) :=
    z.flip.mod b (fun _ t => extend_eq t _ _) (fun _ _ => rfl) (fun _ t => extend_ne t _ _)
  apply z.combine b.iso (ModAlong.high g) x (grow_inside i l q r C)
    (fun _ y => (extend_eq y _ _).symm) _ _ (grow_away u v l q r)
    (fun _ t => extend_ne t _ _)
  · intro k p
    rw [extend_eq (show also C k from p),raised,extend_ne p]
  exact fun _ t => (extend_ne t _ _).symm

theorem Split.unpatch (z : Split (lift C) (lift C) F) (u : C i) (v : C j)
    (g : Growth C q i r j l F) (a : 0 ≤ l)
    (w : Preserves (raised C i l q) (raised C j l r) F) : Preserves q r F := by
  have t := z.preserves w (grow_inside i l q r C)
    (fun _ h => (extend_eq h _ _).symm) (grow_away u v l q r)
  have base := (ModAlong.restore g a t).base
  refine ⟨w.toIso,?_⟩
  intro f k n
  by_cases h : lift C f
  · exact z.local_filter base.filtered (fun _ x => extend_eq x _ _) (fun _ _ => rfl) h n
  have y : lift (also C) f := by rw [lift_other]; exact h
  have d := (z.flip n).mp y
  rw [← price_eq (C:=also C) (q:=raised C i l q) (fun _ t => extend_ne t _ _) y,
    ← price_eq (C:=also C) (q:=raised C j l r) (fun _ t => extend_ne t _ _) d]
  exact w.filtered n

theorem adapt_right (h : ModAlong q i r j l F) {k : I}
    (a : Along r j s k l G) : ModAlong q i s k l (F*G) := by
  obtain ⟨Z,b,g⟩ := h
  exact ⟨Z,b,by rw [←Matrix.mul_assoc]; exact g.mul a⟩


end
end FastLDMI.Tier.Sectional
