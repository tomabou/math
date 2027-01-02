import NR15.Flag.PassOrder

/-! Once a slot has completed, its certificate only observes
the previous heavy child. This makes the archive persistent under
all subsequent insertions, including the other arms of a fork. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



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


variable {W' : Mem Card} {u₁ : Bool} {φ : Dual F (Fin N → F)} {Y₁ : Mem F}

theorem same_arms
    (g : ∀ q, Heavy b₀ a q → ξ q = ξ' q ∧ γ q = γ' q)
    (v : Reads b₀ a n ξ γ ψ u₁ φ Y₁) :
    Reads b₀ a n ξ' γ' ψ u₁ φ Y₁ := by
  refine ⟨v.light,v.hub,?_⟩
  intro q e
  rw [← (g _ e).1,← (g _ e).2]
  exact v.arms q e

theorem same_inlet
    (h : ∀ q, Heavy b₀ a q → W q.val = W' q.val)
    (v : Inlet b₀ a n W P₀) : Inlet b₀ a n W' P₀ := by
  refine ⟨?_,v.new⟩
  intro i j u m y
  obtain ⟨q,e,l⟩ := v.old i j u m y
  exact ⟨q,e,(h q e) ▸ l⟩

theorem persist
    (h : ∀ q, Heavy b₀ a q → W q.val = W' q.val ∧ ξ q = ξ' q ∧ γ q = γ' q)
    (v : Solved b₀ a y s n W Z ξ γ ψ o₁ d P₀ θ) :
    Solved b₀ a y s n W' Z ξ' γ' ψ o₁ d P₀ θ := by
  refine ⟨v.frame,v.grows,v.size,same_inlet (fun _ e => (h _ e).1) v.pack,
    v.extra,v.width,v.flow,v.charged,v.quiet,?_⟩
  intro u φ M t
  exact v.apply u φ M (same_arms (fun _ e =>
    ⟨(h _ e).2.1.symm,(h _ e).2.2.symm⟩) t)

theorem derive (h : Manifest x y s g i d u Z n v θ) :
    ∃ ξ γ, Describes i d θ u ξ γ := by
  have b := Function.leftInverse_invFun h.pos.inj
  let ξ : BasisAt F N := Ledger.touch i d ∘ Function.invFun θ
  let γ : TagAt N := extra 0 (fun j : Fin d.n => Bundle.name u.1 j.val) ∘ Function.invFun θ
  exact ⟨ξ,γ,fun j => congrArg (Ledger.touch i d) (b j),fun j => congrArg
    (extra 0 (fun j : Fin d.n => Bundle.name u.1 j.val)) (b (some j))⟩

end Pass
end Bottom
end NR15.Flag.Ordered
