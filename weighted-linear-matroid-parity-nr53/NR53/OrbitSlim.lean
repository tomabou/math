import NR53.OrbitPrice
import NR53.SliceFeeSelection

/-! Recover the required archive limit and test-row allocation from the existing movement hypotheses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Extra
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}
open Timeline
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → RankedGrid F}
open Track.Cruise (roots)
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ} {g₃ : Device F}
open Track.Cruise.Streaming
variable {B : I → ℕ} {B₀ : ℕ}

/-! Compute the square-root window by scalar operations on the input dimensions. The supplied window is ignored. -/

theorem root_padding {n₀ : ℕ} (o : Padding n n₀ K₀ N₀ s₀) :
    Padding n n₀ K₀ N₀ K₀.sqrt :=
  ⟨o.sub,o.rows,o.cols,o.fit,
    Ordinary.Route.SquareRoot.pos (by have := o.rows;omega),Nat.sqrt_le _⟩

end NR53.Phys.Uncut.Extra
