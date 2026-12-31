import NR53.WireArrange
import NR53.SheetResult
import NR53.Mount

/-! End of P.5 and the conversion in W.10. This theorem
covers any number of positive branches. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}

variable [DecidableEq V] {T : Board F I E V} {s u z : I → ℤ} {a root : I → I}
  {M : Matrix I I F → Matrix I I F} {B : Matrix I I F} {f : Fin p × Bool ≃ I}

structure AtRoot (A : Mat F r p) (J : Selection p) (w : Fin p → ℤ)
    (f : Fin p × Bool ≃ I) (s u z : I → ℤ) (root a : I → I)
    (M : Matrix I I F → Matrix I I F) (B : Matrix I I F) : Prop where
  legal : Board.Legal s z B
  color : ∀ i k, a i = a k → z i % 2 = z k % 2
  side : ∀ i, s (f i) = basisSide J i
  paired : ∀ i k, pairTag i = pairTag k → root (f i) = root (f k)
  fee : ∀ i, u (f (i,false)) + u (f (i,true)) = if i ∈ J then -(2*w i) else 2*w i
  bases : ∀ K, NonsingularOn (M B) (f '' exchanged J K) ↔ CompletePairs A K

end NR53.Phys
