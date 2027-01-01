import FastLDMI.Arms.TJ.Queue.Count

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

structure Report (π : A → V) (J : V → Board I K) (H : I → I → K)
    (T : List (I × I)) (W : List (Label (Idx A I) K)) : Prop where
  length : W.length ≤ Fintype.card I
  effort : Dag.Work W ≤ 28*Fintype.card I
  stack : ∀ x ∈ W, x.2.stack.length ≤ 28*Fintype.card I
  silent : ∀ ρ, QuietList (wide A ρ) W →
    ∀ u ∈ Lane.tags A T, Refuted (symbols (feed π J H)) (wide A ρ) univ u
  first : ∀ ρ x, Leading (wide A ρ) x W → ∀ S n,
    Replay (symbols (feed π J H)) x.2.stack ∅ 0 S n →
    let M := view (symbols (feed π J H)) (wide A ρ)
    FirstPair (symbols (feed π J H)) (wide A ρ) univ (Lane.tags A T) x.1 ∧
      Opt M univ (M x.1.1) (M x.1.2) S ∧ n ≤ S.card
  uniform : Shield.Uniform (feed π J H) W

variable [DecidableEq K] {F : List (Script (Idx A I) K)}

theorem Program.report (p : Program h B s l C v z L J T π H)
    (e : ∀ b, a₀ ≤ b)
    (m : Series (symbols (feed π J H)) (lights (feed π J H)) univ
      (unify a₀) (Lane.tags A T) U φ F) :
    Report π J H T (publish (Lane.tags A T) F) := by
  obtain ⟨b,w⟩ := p.count e m
  have r ρ := m.correct (p.paint e ρ) (.refl _ _)
  have n := r 0
  rw [wide_zero] at n
  obtain ⟨a,x,y⟩ := n.publish
  exact ⟨a.trans_le b,x.trans w,fun _ k => (y _ k).trans w,
    fun _ t => (r _).exhaust t,fun _ _ h _ _ g => (r _).leading h g,
    fun _ q _ l => q.series m l⟩

end Queue

end
end FastLDMI.Arms.TJ
