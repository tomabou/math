import NR15.Flag.EchoEvaluated

/-! A stack of archived levels realizes the successively
assembled physical maps. Each saved level includes its script
and the logical data certified when the level was completed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Echo
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
    {δ : ℝ} (pos : 0 < δ) {H V : Grid F} {k : ℕ}
local notation "p₁" => ((N,Level.count x,u₁) : Params)
local notation "a₁₀" => (((p₁),(M,ℓ),H) : Input F)
local notation "a₁₁" => (((a₁₀),(n,G),V) : Back F)
local notation "b₂" => bank (a₁₀)

abbrev Book (F : Type) := Mem (Save F)

def Committed (b₀ : Level.Sound N x) (M : Fold.Panel F)
    (y : Publication F N (Fin m)) (s : Fin N → ℤ) (ℓ : ℕ)
    (g : Save F) (ψ ψ' : BasisAt F N) :=
  ∃ L, ∃ e : Fin L ≃ Bucket b₀ ℓ, ∃ ξ γ,
    Schedule b₀ M ℓ e ∧ Running b₀ M e y s g.1 g.2 ξ γ ψ L ∧ Moving b₀ ℓ ξ ψ ∧
      Secured b₀ (ℓ+1) ξ ∧ ψ' = rise e ψ ξ

def Stored (b₀ : Level.Sound N x) (M : Fold.Panel F)
    (y : Publication F N (Fin m)) (s : Fin N → ℤ) (ℓ : ℕ)
    (Z : Book F) (ψ : BasisAt F N) :=
  ∃ X : ℕ → BasisAt F N, X 0 = axis F ∧ X ℓ = ψ ∧
    ∀ j < ℓ, Committed b₀ M y s j (Z j) (X j) (X (j+1))

variable {P : Book F} (old : Stored r.sound M y s ℓ P ψ)

theorem empty (P : Book F) : Stored b₀ M y s 0 P (axis F) :=
  ⟨fun _ => axis F,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

include r sch p old in
theorem append (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound (ℓ+1) ξ) :
    Stored r.sound M y s (ℓ+1) (store P ℓ (n,G)) (rise e₀ ψ ξ) := by
  obtain ⟨X,a,g,b⟩ := old
  let W := fun j => if j ≤ ℓ then X j else rise e₀ ψ ξ
  refine ⟨W,(ite_eq_left (Nat.zero_le _)).trans a,ite_eq_right (Nat.not_succ_le_self _),?_⟩
  intro j v
  by_cases c : j = ℓ
  · subst j
    rw [store_same,show W ℓ = ψ from (ite_eq_left le_rfl).trans g,
      show W (ℓ+1) = rise e₀ ψ ξ from ite_eq_right (by omega)]
    exact ⟨L,e₀,ξ,γ,sch,p,mov,sec,rfl⟩
  have d : j < ℓ := by omega
  dsimp only [W]
  rw [store_other _ _ c,ite_eq_left d.le,ite_eq_left (show j+1 ≤ ℓ from d)]
  exact b j d

end Echo
end Pass
end Bottom
end NR15.Flag.Ordered
