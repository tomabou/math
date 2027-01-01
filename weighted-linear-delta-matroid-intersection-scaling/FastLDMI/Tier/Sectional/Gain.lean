import FastLDMI.Tier.Sectional.Level
import FastLDMI.Tier.Sectional.Chart
import FastLDMI.Rebuild.Normalize

/-! # From a global attained score to an admissible local hub -/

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


variable {q r : I → ℤ} {D E : Finset I} {l b : ℤ}

theorem paired (z : Split (lift C) (lift C) F)
    (h : Polar.Even (part (lift C) F * graph (within C U) 0)) :
    Paired C (F * graph U 0) :=
  fun _ y => h _ ((chart_partition z).mp y).1

theorem score_gain (e : cost (grow q i l) D = cost q D) :
    score (grow q i l) D = score q D + shift I l := by
  have y := grow_value q i l univ
  rw [if_pos (mem_univ _),card_univ] at y
  change (∑ j, grow q i l j) = (∑ j, q j) + 2*l - (Fintype.card I : ℤ)*l at y
  rw [score_eq,score_eq,e,y,shift]
  ring

def Attained (P : Rep I K) (q : I → ℤ) (i : I) (l : ℤ) (D : Finset I) (j : I) :=
  Shows P D ∧ Single i D j ∧ Along (flipPrice q D) j q i l (straight P D)

theorem gain (z : Split (lift C) (lift C) F) (a : Iso (part (lift C) F))
    (h : Polar.Even (part (lift C) F * graph (within C U) 0))
    (u : 0 < l) (s : Under (F * graph U 0) q b)
    (t : Level (F * graph U 0) (raised C i l q) (b + tax C i l q)) :
    ∃ D j, Attained (part (lift C) F * graph (within C U) 0) q i l D j := by
  obtain ⟨W,v,_,_,e⟩ := certifies s (paired z h) i u.le t
  have m := cut_peak z v
  obtain ⟨j,d,y⟩ := simultaneous (a.map (coord_plane _)) m.bound h u m.showAt (score_gain e)
  exact ⟨_,j,m.showAt,d,y⟩

theorem Level.forward (s : Under R q b) (p : Plane R) (a : Preserves r q F)
    (t : Level R q b) : Level (F * R) r b := by
  obtain ⟨D,d⟩ := (a.toIso.map p).peak r
  obtain ⟨E,g,w⟩ := t
  have u := (a.under_iff p).mp d.bound E g
  have y := s.map p a D d.showAt
  exact ⟨D,d.showAt,by omega⟩


end
end FastLDMI.Tier.Sectional
