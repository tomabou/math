import FastLDMI.Drift.Swap

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


include w

theorem law (b : s.hub i = h) (g : V → K) (l : ℕ) :
    Even.Ring (used s B f g i l) (flux (F s B h f) (Q s B h g i) l)
      (flux (P s B h f i) (G s B h g) l) := by
  have q : Fresh (pool Bool (other s h)) (src V) (prb V) (top i) (rear i) := by
    constructor <;> simp [src,prb,top,rear,pool,b]
  have e := valuation (duplicate_alt s.hub w.alt f g) q (empty (w:=w) b) l
  have z₁ : low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (src V) (top i)) =
      F s B h f := by
    funext l;apply propext
    exact (rename b w.heavy false).trans (solo (b:=false) rfl)
  have z₂ : low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (prb V) (top i)) =
      G s B h g := by
    funext l;apply propext
    exact (rename b w.heavy true).trans (solo (b:=true) rfl)
  have z₃ : low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (src V) (rear i)) =
      P s B h f i := by
    funext l;exact propext (solo (b:=false) rfl)
  have z₄ : low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (prb V) (rear i)) =
      Q s B h g i := by
    funext l;exact propext (solo (b:=true) rfl)
  rwa [used_iff (w:=w) b,z₁,z₂,z₃,z₄] at e

theorem F_zero : F s B h f 0 ↔ f h ≠ 0 := by
  rw [F,low_zero,Even.pair,insert_empty_eq,reg_two (duplicate_alt _ w.alt _ _)]
  change f (s.hub h) ≠ 0 ↔ _
  rw [w.heavy]

theorem P_zero (i : V) : P s B h f i 0 ↔ f i ≠ 0 := by
  rw [P,low_zero,Even.pair,insert_empty_eq,reg_two (duplicate_alt _ w.alt _ _)]
  rfl

theorem G_zero (g : V → K) : G s B h g 0 ↔ g h ≠ 0 := by
  rw [G,low_zero,Even.pair,insert_empty_eq,reg_two (duplicate_alt _ w.alt _ _)]
  change g (s.hub h) ≠ 0 ↔ _
  rw [w.heavy]

theorem Q_zero (g : V → K) (i : V) : Q s B h g i 0 ↔ g i ≠ 0 := by
  rw [Q,low_zero,Even.pair,insert_empty_eq,reg_two (duplicate_alt _ w.alt _ _)]
  rfl


end
end FastLDMI.Drift
