import NR15.Flag.PalePull

/-! Order of nonhub slots in the ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 Finset Submodule
open scoped Classical
variable {F V I E J X : Type} [Field F] [AddCommGroup V] [Module F V]
    {v : X → V} {rank : J → ℕ} {pick : J → I} {block : J → E}
    {eval : E → I → X} {key : E → ℕ} {score : I → ℕ}
    {ord : X → X → Prop} {L : V →ₗ[F] V}

open NR15.Root.Slots
variable {n : ℕ} {i j : Fin n}

def token (i : Fin n) := n - i.val - 1

theorem earlier : token i < token j ↔ j < i := by
  unfold token
  omega

theorem placed (n : ℕ) : aboveRank (@token n) = place n := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    change token i + 1 = n-i.val
    unfold token
    omega

theorem ordered (n : ℕ) : Function.Injective (@token n) := by
  intro i j e
  unfold token at e;omega

variable {Y : I → Type} {r : ∀ i,Y i → ℕ} {π : I → ℕ}
  {v : (∀ i,Y i) → V} {src₀ : J → ∀ i,Y i}

theorem weaker (t : Trace F (Wins π r) v src₀ (v ∘ src₀) rank) :
    Trace F (Weak r) v src₀ (v ∘ src₀) rank :=
  { t with upper := fun i b e n => t.upper i b (wins e n) n }
end NR15.Flag.Ordered.Pale
