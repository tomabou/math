import FastLDMI.Arms.TJ.Crowd.Origin

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Crowd

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {p q : Portal V K}

def flip (p : Portal V K) : Portal V K := { p with F := p.E, E := p.F }

theorem next_zero :
    (p.advance h B X).E x = 0 ↔ p.E x = 0 ∧
      ∀ t, Packet h X.zone t → p.E (echo B t X.normal) = 0 ∨ B X.pivot ⬝ᵥ x = 0 :=
  advance_F_zero (p:=flip p)

theorem linked (a : ∀ r, p.E r = 0 ↔ q.E r = 0) :
    ∀ r, (p.process h B P).E r = 0 ↔ (q.process h B P).E r = 0 := by
  induction P generalizing p q with
  | nil => exact a
  | cons X P ih =>
    exact ih (p:=p.advance h B X) (q:=q.advance h B X) (by
      intro r
      rw [next_zero,next_zero]
      simp only [a])

theorem parallel (b : ∀ r, p.E r = 0 ↔ q.E r = 0) (n : q.F r ≠ 0)
    (e : p.det x r = 0) (u : p.det y r = 0)
    (i : q.det x r = 0) (j : q.det y r = 0) : p.det x y = 0 := by
  by_cases z : p.E r = 0
  · rw [Portal.det,(b r).mp z,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at i j
    rw [Portal.det,(b x).mpr (i.resolve_left n),(b y).mpr (j.resolve_left n)]
    simp
  apply (mul_eq_zero.mp (show p.E r * p.det x y = 0 from ?_)).resolve_left z
  unfold Portal.det at e u ⊢
  linear_combination p.E y * e - p.E x * u

theorem parallel_wall (a : Clean h B s) (r : V → K)
    (m : ∀ Y ∈ L, ∀ b, ¬Y.off b → hit h B s f b)
    (b : ∀ r, p.E r = 0 ↔ q.E r = 0)
    (n : q.F r ≠ 0)
    (u : ∀ t, Packet h s t → p.det (echo B t f) r = 0)
    (v : ∀ t, Packet h s t → q.det (echo B t f) r = 0) :
    Wall p L := by
  intro X i Y j x y w z
  exact parallel b n (extend_cover a (m _ i) (p.left r) u _ w)
    (extend_cover a (m _ j) (p.left r) u _ z)
    (extend_cover a (m _ i) (q.left r) v _ w)
    (extend_cover a (m _ j) (q.left r) v _ z)

end Crowd

end
end FastLDMI.Arms.TJ
