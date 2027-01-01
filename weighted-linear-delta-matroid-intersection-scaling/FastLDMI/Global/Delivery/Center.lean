import FastLDMI.Global.Delivery.Pair

/-! # The central divide-and-conquer step -/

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

include cfg ok in
theorem split_ok (ih : Handles β γ M R m a S d f)
    (g : 1 < l.length) (h : l.length ≤ 2^(d+1)) (size : mass l ≤ a)
    (input : Agrees (zone l Y) X A) {z : Pack V K × Pack V K} (q : River.Halves l d z) :
    (pair f (scope l) z.1 z.2 X).Ensures (Middle l X A)
      (price β γ R S M a m (scope l).card d z.1 +
       price β γ R S M a m (scope l).card d z.2 +
       (30+mass l*12)) := by
  obtain ⟨rfl,p,w,t,b⟩ := q
  exact pair_ok ih ok p w t b size input

include cfg ok in
theorem center_pair (ih : Handles β γ M R m a S d f)
    (g : 1 < l.length) (h : l.length ≤ 2^(d+1)) (size : mass l ≤ a)
    (input : Agrees (zone l Y) X A)
    (e : Pack V K) (s u : Stage V K) :
    (center w f (scope l) l s (u::e) X).Ensures
      (Middle l X A) (inner β γ R S M a (d+1) l) := by
  let z := (River.cut l l).val
  have q : River.Halves l d z := River.halves g h
  have b := split_ok cfg ok ih g h size input q
  have h' : price β γ R S M a m (scope l).card d z.1 +
       price β γ R S M a m (scope l).card d z.2 +
       (80+mass l*40) ≤ inner β γ R S M a (d+1) l := by
    have r := inner_pair (l:=z.1) (r₀:=z.2) (β:=β) (γ:=γ) (R:=R) (S:=S) (a:=a) (d:=d)
      cfg.base cfg.high (by rw [q.split]; omega)
    rw [q.split] at r
    exact r
  apply Ensures.mono _ h'
  unfold center
  apply Ensures.mono
  · apply inspect_cons
    apply after_time (River.cut_ok l l (by omega)).2
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    exact b
  have := mass_len l
  omega

end
end FastLDMI.Global.Delivery
