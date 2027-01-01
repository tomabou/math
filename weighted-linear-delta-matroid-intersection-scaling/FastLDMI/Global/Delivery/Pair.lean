import FastLDMI.Global.Delivery.Divide

/-! # Calling both children on precisely the displaced coordinates -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}
variable {f : Action V W K} (menu : Menu S H)

theorem pair_ok (ih : Handles β γ M R m a S d f)
    (h : Suitable M R γ S (l++r₀)) (p : 0 < l.length) (q : 0 < r₀.length)
    (e : l.length ≤ 2^d) (g : r₀.length ≤ 2^d)
    (size : mass (l++r₀) ≤ a) (input : Agrees (zone (l++r₀) Y) X A) :
    (pair f (scope (l++r₀)) l r₀ X).Ensures (Middle (l++r₀) X A)
      (price β γ R S M a m (scope (l++r₀)).card d l +
       price β γ R S M a m (scope (l++r₀)).card d r₀ +
       (30+mass (l++r₀)*12)) := by
  have sm := (scope_len _).trans size
  have lm : mass l ≤ mass (l++r₀) := by rw [mass_add]; exact Nat.le_add_right ..
  have rm : mass r₀ ≤ mass (l++r₀) := by rw [mass_add]; exact Nat.le_add_left ..
  have u := ih l _ X A (first h) p e (lm.trans size) sm (lift_left input)
  let c := (scope (l++r₀)).card
  apply Ensures.mono (n:=price β γ R S M a m c d l+1+(2+1+(2+1+
    (price β γ R S M a m c d r₀+1+(2+1+(2+1+(3+mass (l++r₀)*12+1+4)))))))
  · unfold pair
    apply Ensures.then_do u
    rintro ⟨B,P⟩ z
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Ensures.then_do (ih r₀ _ B (result l A) (second h) q g
      (rm.trans size) sm (lift_right z))
    rintro ⟨E,Q⟩ w
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    have b : P.length ≤ mass (l++r₀) := by
      rw [show P = generated l A from z.2.2]
      exact (mass_width ..).trans lm
    apply Pulse.fixed (River.chain_val P Q)
      ((River.chain_time P Q).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _))
    exact ⟨assemble z w,le_rfl⟩
  unfold c
  omega

end
end FastLDMI.Global.Delivery
