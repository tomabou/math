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

namespace LogSafe

theorem bump {e₁ : Fin p ↪ Fin n} {B : Base I n} {A : Form F (Fin p → F)}
    {Z : List (Fin p)} (w : LogSafe h u D m) (z : Change e₁ B D D' A Z) :
    LogSafe h (u+1) D' (m+1) := by
  refine ⟨by have := w.1;omega,fun i => ?_⟩
  rw [z.update]
  change (insert (D' i).pin (D i).touched).ncard ≤ _
  exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (w.2 i))

theorem moved (w : LogSafe h u D m) (z₁ : ∀ i, Moved φ (D i) (D' i)) :
    LogSafe h u D' m := by
  refine ⟨w.1,fun i => le_trans ?_ (w.2 i)⟩
  apply Set.ncard_le_ncard_of_injOn φ (fun j q => ((z₁ i).touched j).mp q) φ.injective.injOn

theorem begin_at (B : Base I n) (w : m ≤ h.H*h.H/4) :
    LogSafe h 0 (starter F B) m :=
  ⟨by omega,fun i => by change (∅ : Set (Fin n)).ncard ≤ _; simp⟩

theorem same (w : LogSafe h u D m) {B : Base I n} {d : Binder F}
    (s : Binder.Bound d B D m) (s' : Binder.Bound d B D' m) :
    LogSafe h u D' m := by
  refine ⟨w.1,fun i => le_trans ?_ (w.2 i)⟩
  rw [← Set.fintypeCard_eq_ncard,← Set.fintypeCard_eq_ncard,
    ← (s.log.localData i).matrix.names.count,← (s'.log.localData i).matrix.names.count]

end LogSafe


end NR15.Stairs
