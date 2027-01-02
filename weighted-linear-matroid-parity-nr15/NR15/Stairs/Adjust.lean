import NR15.Stairs.Tower

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

variable {deck deck' : Deck F} {m₀ : Maps}

open Pitch
variable {E E' : Mem ℕ} {D D' : I → Act F n} 

theorem LogSafe.mono (w : LogSafe h u D m) (p₁ : u ≤ v) :
    LogSafe h v D m := ⟨w.1.trans (Nat.add_le_add_left p₁ _),fun i => (w.2 i).trans p₁⟩

def Extra (h : Pitch) (i : ℕ) (E E' : Mem ℕ) := ∀ j, i < j → j ≤ h.d + 1 → E j ≤ E' j

theorem Extra.refl : Extra h i E E := fun _ _ _ => le_rfl

theorem Extra.below (w : Extra h i E E') (t : i ≤ j) : Extra h j E E' :=
   fun _ p => w _ (lt_of_le_of_lt t p)

theorem Tower.adjust (w : Tower h deck c E i u P g)
    (z₁ : ∀ j, i ≤ j → j ≤ h.d → deck' j = deck j)
    (q : Enough h c e i u v) (q' : Extra h i E E') :
    Tower h deck' e E' i v P g := by
  induction w generalizing v with
  | empty w => exact .empty w
  | @step _ _ _ _ _ _ _ _ i u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ made safe slot pos travel clock older ih =>
    have a₁ := made.level
    have a₂ := q i le_rfl a₁
    have a₃ := z₁ i le_rfl a₁
    exact .step made (safe.mono (q' _ (Nat.lt_succ_self i) (Nat.succ_le_succ a₁)))
      (by rw [a₃]; exact slot) (by rw [a₃]; exact pos) travel (by omega)
      (ih (fun j l => z₁ j (by omega)) ((q.below (Nat.le_succ _)).expand t)
        (q'.below (Nat.le_succ _)))

theorem Tower.usable (w : Tower h deck c E i u P g)
    (z₀ : h.Valid) (z₁ : Fresh h.P h.d c) (t : i ≤ h.d) : Usable h c i g := by
  cases w with
  | empty => omega
  | step made _ _ _ travel clock => exact made.fresh.used travel z₀ z₁ t le_rfl (by omega)

theorem Tower.bare (w : Tower h deck c E i u P g)
    (t : h.d < i) : Bare P := by
  cases w with
  | empty p => exact p
  | step made => have := made.level; omega


end NR15.Stairs
