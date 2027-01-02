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

def spin (n i : ℕ) (deck : Deck F) (m : Maps) : Deck F :=
  store deck i (Cargo.compose n (deck i).1.1 (deck i).1.2 m.1 m.2,(deck i).2)

theorem Tower.advance (w : Tower h deck c E i u P g)
    (p : Move h ψ P g Q f r s) (a₁ : r ≤ h.height i)
    (data : Mapped ψ m₀)
    (q : Enough h c e i u (v+s)) (q' : Extra h i E E') :
    Tower h (spin n i deck m₀) e E' i v Q f := by
  cases w with
  | empty w => exact .empty (w.shift p.coupled)
  | @step _ _ _ _ _ _ _ _ i u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ made safe slot pos travel clock older =>
    have ht := travel.trans p
    refine .step made (safe.mono (q' _ (Nat.lt_succ_self i) (Nat.succ_le_succ made.level)))
      (by rw [spin,store_same]; exact slot)
      (by rw [spin,store_same]; exact next_indices pos data) (ht.more (max_le le_rfl a₁) le_rfl)
      (q.delay clock made.level) ?_
    refine older.adjust (fun j l _ => store_other _ _ (by omega)) ?_ (q'.below (Nat.le_succ _))
    rw [show v + (t+s) = (v+s)+t by omega]
    exact (q.below (Nat.le_succ _)).expand _


end NR15.Stairs
