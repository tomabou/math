import NR53.WideLabPullPrint
import NR53.WideLabPullAll

/-! The whole rollback has a scalar program with a rank-batched period cost. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

variable {d : Desk F} {w₀ : J → Desk F}

variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}

open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}

namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}

open Replace Replace.Passage
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {u₂ : Factors F}
  {mp : Hand.Mix F} {a₃ : Ids}

open Branched.Rescan.Period.Hidden
variable {W₀ : Fin n → Fin n → F} {R₁ : Reduce.Peel.State F} {η N : ℕ}
  {a₄ : Tables} {board₀ : Flip.Board F} {X₁ : Type} [Fintype X₁]
  {τ₁ : Reprice.Task X₁ n}

open Repair.Actual
variable {n₀ r₂ η₀ N₀ m₃ : J → ℕ} {u₄ : J → Tables}
  {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F} {d₂' : J → Desk F}
  {g₀ : J → Grid F}

structure Allow (n r η N : ℕ) (x : Cabinet F) (a : Tables) (b : Flip.Board F)
    (d : Desk F) (k : ℕ) (g : Grid F) (δ : ℝ) : Prop where
  board : Invoice n r η N x a b d δ
  probes : Fits (complete n r x a d k g) δ (price δ n η)

theorem permitted (h : Closing d e B D k σ H) (t : CutList l₀)
    (v : Hidden.Ticket n r η N x a₄ board₀)
    (c : k+1 ≤ 64*η^12) (u : b₁ ≤ 256*η^12) (p : 0 < δ)
    (l : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12) (rows : Grid F) :
    Allow n r η N x a₄ board₀ d b₁ rows δ :=
  ⟨h.invoice t p v c l,funded h t v c u p⟩

theorem paid_program (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Allow (n₀ i) (r₂ i) (η₀ i) (N₀ i) (x₂ i) (u₄ i) (b₂ i) (d₂' i) (m₃ i) (g₀ i) δ) :
    Paid F (fun i => (((Uncut.thin (x₂ i),u₄ i,b₂ i),d₂' i),m₃ i,g₀ i))
      (fun i => program (n₀ i) (r₂ i) (x₂ i) (u₄ i) (d₂' i) (m₃ i) (g₀ i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let I := fun i => (((Uncut.thin (x₂ i),u₄ i,b₂ i),d₂' i),m₃ i,g₀ i)
  let Λ := fun i => entryFee δ (η₀ i) (N₀ i) 15
  have a := Paid.input (F:=F) (a:=I) (T:=Λ)
  have v := a.fst.seq (paid_print e t (fun i => (q i).board))
  exact (v.pair (a.fst.snd.pair a.snd)).seq ((paid_reply _ e
    (fun i => (q i).probes)).grow 2000000000 (fun i => by
      rw [Nat.cast_ofNat]
      exact bill e t (q i).board.ticket))

end Pull
end Ledger
end NR53.Wedge.Spin.Deferred
