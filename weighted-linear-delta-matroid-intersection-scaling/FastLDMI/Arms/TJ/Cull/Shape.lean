import FastLDMI.Arms.TJ.Cull.Parts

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

theorem pair_model (v : Direct M) (k₀ : k ∈ A) (y : (M j).r k = 0)
    (u : Arrange (color A φ (φ k)) (φ k) t j G i H d)
    (p : Model M A φ P (M i) d a U l₀)
    (q : Model M A φ Q X a b R l₁)
    (h : Partition (φ k) U R Z) :
    ∃ s, Model M A φ (joined M A φ k P w (M j) Q) X j b Z s := by
  refine ⟨_,split_model (v:=Style.pair) (e:=decide (φ k < j)) k₀ p q h ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [if_pos y]
    cases u with
    | keep a => exact min_eq_right a
    | flip a => exact min_eq_left a.le
  · rw [if_pos y,v];rfl
  · exact if_pos y
  · exact if_pos y
  · exact if_pos y
  intro ρ
  cases u with
  | keep a => simp [Style.give,Style.hold,v _,Term.val,flip,not_lt.mpr a]
  | flip a => simp [Style.give,Style.hold,v _,Term.val,flip,a]

theorem temp_model (v : Direct M) (k₀ : k ∈ A) (y : (M j).r k ≠ 0)
    (p : Model M A φ P (trial M X t j k) (φ k) a U l₀)
    (q : Model M A φ Q (M j) a b R l₁)
    (h : Partition (φ k) U R Z) :
    ∃ s, Model M A φ (joined M A φ k P w (trial M X t j k) Q) X j b Z s := by
  let α := (X.mask t).r k / (M j).r k
  refine ⟨_,split_model (v:=Style.temp α) (e:=true) k₀ p q h ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact if_neg y
  · simp [trial,Symbol.diff,Term.size,Symbol.mask,v _,y]
  · rw [if_neg y,v];rfl
  · exact if_neg y
  · simp [trial,Symbol.diff,negB,y,α]
  intro ρ
  simp [trial,Symbol.diff,Symbol.mask,v _,Term.val,Style.hold,Style.give,flip,α,sub_eq_add_neg]

end Cull

end
end FastLDMI.Arms.TJ
