import FastLDMI.Tier.Sectional.Grow

/-!
# Transporting attainment through a change of coordinates and a grow

The certificate is a bound on the score, together with an attaining
coordinate support. Its value changes by the same amount for all hub
choices in the component. This keeps the accounting independent of the
adaptive decisions made while replaying the fans.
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

variable {q r : I → ℤ} {D E : Finset I} {l b : ℤ}

def Level (P : Rep I K) (q : I → ℤ) (b : ℤ) :=
  ∃ D, Shows P D ∧ score q D = b

def Charged (P : Rep I K) (q : I → ℤ) (b : ℤ) :=
  Under P q b ∧ Level P q b

def Paired (C : I → Prop) (P : Rep I K) :=
  ∀ D, Shows P D → (within C D).card % 2 = 0

theorem start_level (q : I → ℤ) (D : Finset I) :
    score q D = - ∑ i, flipPrice q D i := by
  rw [score_eq,flip_sum]; omega

theorem Upper (s : Under R q b) (t : Level R q b) :
    ∃ D, Peak R q D ∧ score q D = b := by
  obtain ⟨D,g,h⟩ := t
  exact ⟨D,⟨g,h.symm ▸ s⟩,h⟩

theorem increase (s : Under R q b) (v : Paired C R) (h : I) (u : 0 ≤ l) :
    Under R (raised C h l q) (b+tax C h l q) :=
  fun D p => (rise_le C q h u (v D p)).trans (add_le_add_left (s D p) _)

theorem certifies (s : Under R q b) (v : Paired C R) (h : I) (u : 0 ≤ l)
    (t : Level R (raised C h l q) (b+tax C h l q)) :
    ∃ D, Peak R q D ∧ Peak R (raised C h l q) D ∧
      score q D = b ∧ cost (grow q h l) (within C D) = cost q (within C D) := by
  obtain ⟨D,p,z⟩ := Upper (increase s v h u) t
  have j := s D p.showAt
  have a := rise_le C q h u (v D p.showAt)
  have e : score q D = b := by omega
  exact ⟨D,⟨p.showAt,e.symm ▸ s⟩,p,e,rise_exact C q h l (by omega)⟩

theorem below (s : Under R q b) (v : Paired C R) (h : I) (u : 0 ≤ l)
    (t : Level R (raised C h l q) (b+tax C h l q)) : Level R q b := by
  obtain ⟨D,p,_,e,_⟩ := certifies s v h u t
  exact ⟨D,p.showAt,e⟩

theorem back {P : Rep I K} (s : Under P q b) (p : Plane P) (a : Preserves r q F)
    (t : Level (F * P) r b) : Level P q b := by
  obtain ⟨D,d⟩ := p.peak q
  obtain ⟨E,g,w⟩ := t
  have u := d.bound.map p a E g
  have y := s D d.showAt
  exact ⟨D,d.showAt,by omega⟩

end
end FastLDMI.Tier.Sectional
