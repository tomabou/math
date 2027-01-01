import FastLDMI.Arms.TJ.Cull.Pattern

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {x y u : K} {g : Bool} {tag : I × I}

namespace Pattern

theorem match_bits (p : Pattern P a b k l₀) (U : Finset I) (tag : I × I) :
    Matching (Allowed U) (P.deck [] tag) (chosen U a b l₀).bits := by
  have m := Trail.sound p.fresh U (trialSpace U a b)
  constructor
  · have e := m.size (0 : I → K) ((0 : I → K) a) ((0 : I → K) b)
    rw [p.run] at e
    have z := congrArg List.length (testing 0 P [] tag)
    simp only [tests,List.length_map] at z
    exact z.trans e
  intro n
  unfold chosen
  rw [m.detect]
  constructor
  · rintro ⟨ρ,x,y,h,q,j⟩
    obtain ⟨η,u,f⟩ := p.install h q
    rw [f] at j
    exact ⟨η,u,by rw [testing];exact j⟩
  rintro ⟨ρ,h,r⟩
  refine ⟨ρ,_,_,h,enough h,?_⟩
  rw [testing] at r
  rw [p.run];exact r

theorem blocked (p : Pattern P a b k l₀) (h : Allowed U ρ) (s : P.Silent ρ) :
    Can (chosen U a b l₀).free (ρ k) := by
  have m := Trail.sound p.fresh U (trialSpace U a b)
  have y := m.fail h (enough h) (by rw [p.run];exact (inactive _ _).mpr s)
  dsimp only at y
  rw [p.run] at y
  exact y.2.2

theorem make (p : Pattern P a b k l₀) (r : Can (chosen U a b l₀).free x) :
    ∃ η, Allowed U η ∧ P.Silent η ∧ η k = x := by
  have m := Trail.sound p.fresh U (trialSpace U a b)
  obtain ⟨d,ρ,h,s,g⟩ := m.fill _ r
  obtain ⟨η,u,y⟩ := p.install h d
  rw [y] at s g
  exact ⟨η,u,(inactive _ _).mp s,g⟩

end Pattern

end Cull

end
end FastLDMI.Arms.TJ
