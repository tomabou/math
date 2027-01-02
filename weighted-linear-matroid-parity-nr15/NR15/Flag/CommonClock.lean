import NR15.Stairs.Adjust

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


/-- A price change does not reorder axes and therefore leaves every
entry in the suspended decks unmodified. -/
theorem Tower.priced (w : Tower h deck c E i u P g)
    (p : Travel h (Equiv.refl _) g f 0 s)
    (q : Enough h c e i u (v+s)) :
    Tower h deck e E i v P f := by
  cases w with
  | empty w => exact .empty w
  | @step _ _ _ _ _ _ _ _ i u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ made safe slot pos travel clock older =>
    have ht := travel.trans (Move.local_step p)
    refine .step made safe slot pos (ht.more (max_le le_rfl (Nat.zero_le _)) le_rfl)
      (q.delay clock made.level) ?_
    refine older.adjust (fun _ _ _ => rfl) ?_ Extra.refl
    rw [show v + (t+s) = (v+s)+t by omega]
    exact (q.below (Nat.le_succ _)).expand _

end NR15.Stairs

