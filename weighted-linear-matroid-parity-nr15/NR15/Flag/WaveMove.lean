import NR15.Flag.WaveBalance
import NR15.Flag.WaveCode

/-! Transfer every right-hand query through the already solved
left interval and preserve its timestamp assignment. -/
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

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}

variable {a₀ b₁ c₁ d₁ : ℕ}
    (p : Population b₀ M e n Q ψ Φ) (pos : 0 < δ)


def frame (Q : Feed F) (G : Archive F) (a b : ℕ) (V : Duo (Grid F)) : State F :=
  ((Q,G),(a,b),V)

def crossPort (Q : Feed F) (G : Archive F) (a b c : ℕ) (V : Duo (Grid F)) (u : Bool) : Port F :=
  ((Patch.scene (width Q) (Wave.start Q) a (b-a) u G,c),bank Q u,choice V u)

def through (Q : Feed F) (G : Archive F) (a b c : ℕ) (V : Duo (Grid F)) :=
  (result (crossPort Q G a b c V false),result (crossPort Q G a b c V true))

variable (running : Running b₀ M e y s n G ξ γ ψ b₁)
    (l : Live e n ξ γ ψ Q Φ a₀ c₁ V)
    (h : a₀ ≤ b₁) (q : b₁ ≤ c₁)

include p h running z₀
include pos q in
theorem crossing (u : Bool) :
    Sends δ (crossPort Q G a₀ b₁ c₁ V u) (result (crossPort Q G a₀ b₁ c₁ V u))
      (budget δ e Q a₀ c₁) := by
  have hp := p.width
  have hs := p.start
  unfold crossPort
  rw [hp,hs]
  have m : a₀+(b₁-a₀)=b₁ := Nat.add_sub_of_le h
  refine ⟨?_,_,⟨rfl,_,_,Patch.fit (u₁:=u) z₀ running m.le injective,le_rfl⟩,?_⟩
  · exact (le_add_of_nonneg_left (add_nonneg (tariff_pos pos _ _ _ _ _)
      (basis_pos pos _ _ _))).trans ((marginals pos e Q a₀ c₁).2 u)
  change Patch.fee _ _ _ (ids (bank Q u) (a₀+(b₁-a₀)) c₁).1 (b₁-a₀) ≤ _
  rw [m]
  exact replay_cost pos h q

include l in
theorem right_live :
    Live e n ξ γ ψ Q Φ b₁ c₁ (through Q G a₀ b₁ c₁ V) := by
  intro u
  have x : choice (through Q G a₀ b₁ c₁ V) u = result (crossPort Q G a₀ b₁ c₁ V u) := by
    cases u <;> rfl
  rw [x,crossPort,p.width,p.start]
  have m : a₀+(b₁-a₀)=b₁ := Nat.add_sub_of_le h
  have g := Loaded.advanced z₀ running (l u) m.le
  rw [m] at g
  exact g

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
