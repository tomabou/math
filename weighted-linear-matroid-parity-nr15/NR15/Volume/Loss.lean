import NR15.Volume.Ribbon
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


theorem charge_cold (q : Trail a b L) (z : Scope p b χ (future b L) t)
    (X : List (Fin n)) (i : Fin n) :
    p.2.2 * unmarked b X i (cut p b (future b L) i) ≤ cold p X L := by
  let u := cut p b (future b L) i
  have y : u ≤ high b i := (bounded ..).trans (z.frame.short _)
  rw [unmarked,← Nat.card_Ico]
  refine bill (a:=b) (i:=i) (fun d w => (z.big_iff.mp (mem_Ico.mp w).2).2) ?_
  intro j
  apply number_ge q.rev
  intro d w
  obtain ⟨e,v⟩ := mem_filter.mp w
  obtain ⟨l,m⟩ := mem_Ico.mp e
  have y₀ := z.big_iff.mp m
  rw [zone_same v,← eq_future q]
  exact ⟨z.frame.full _ _ y₀.1 _ v,y₀.2,fun h => l.not_gt ((touched_iff z.table y m).mp h)⟩


end NR15.Volume
