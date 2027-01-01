import FastLDMI.TS2.Atlas.Kept

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Atlas

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

namespace Kept
variable (b : Grid D d γ) (u : Kept d U z y)
    (inside : ∀ i, C i → D i) (off : ∀ i, C i → ¬U i)
include b u inside off

theorem record {J : Type} [Fintype J] [DecidableEq J] {e : J → V} (t : Span C e) :
    (snap d γ y).read e = (snap d γ z).read e := by
  have w (i) := u.rows b (inside (e i) (t.mem i)) (off (e i) (t.mem i))
  have p : (snap d γ y).height ∘ e = (snap d γ z).height ∘ e :=
    funext fun i => (w i).1
  have q : (snap d γ y).grade.submatrix e e = (snap d γ z).grade.submatrix e e := by
    ext i j
    exact congrFun (w i).2.2 (e j)
  simp only [Info.read,p,q,show ∀ i, (snap d γ y).output (e i) = (snap d γ z).output (e i) from
    fun i => (w i).2.1]

theorem contained (o : Contained C (snap d γ z)) : Contained C (snap d γ y) := by
  intro i hi j t
  obtain ⟨_,r,k⟩ := u.rows b (inside i hi) (off i hi)
  rw [r,k]
  exact o i hi j t

theorem solved (s : Solved mode P C h q L (snap d γ z)) :
    Solved mode P C h q L (snap d γ y) := by
  have v := u.contained b inside off s.off
  cases mode
  · change Genuine.Done P C h q L _ at s ⊢
    refine ⟨v,?_⟩
    intro _ _ _ _ t k m
    rw [u.record b inside off t]
    exact s.correct t k m
  change Glue.Done P C h q L _ at s ⊢
  refine ⟨v,?_,?_⟩
  · intro _ _ _ _ t
    rw [u.record b inside off t]
    exact s.cheap t
  intro _ _ _ _ t k m
  rw [u.record b inside off t]
  exact s.correct t k m

end Kept

end Atlas

end
end FastLDMI.TS2
