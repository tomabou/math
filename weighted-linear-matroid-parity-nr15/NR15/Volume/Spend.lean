import NR15.Volume.Drain
import NR15.Volume.Regions
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}


theorem charge_lost (q : Trail a b L₁) (v : Trail b c L₂)
    (z : Scope p b χ (future b L₁) t) (i : Fin n) :
    opens p b c L₂ + p.2.2 * lost b c L₂ i (cut p b (future b L₁) i) ≤
      opens p a c (L₁++L₂) := by
  rw [← split p q v]
  apply Nat.add_le_add (Nat.le_add_left ..)
  rw [← card_range (lost ..)]
  refine bill (a:=b) (i:=i) (fun d w =>
    (z.big_iff.mp ((lt_min_iff.mp (mem_range.mp w)).2)).2) ?_
  intro j
  rw [← card_range (spent ..)]
  apply card_le_card
  intro d w
  obtain ⟨g,y⟩ := mem_filter.mp w
  obtain ⟨e,h⟩ := lt_min_iff.mp (mem_range.mp g)
  exact mem_range.mpr <| lt_min (z.frame.full _ _ (z.big_iff.mp h).1 _ y)
    (v.closed.full _ _ e _ y)


end NR15.Volume
