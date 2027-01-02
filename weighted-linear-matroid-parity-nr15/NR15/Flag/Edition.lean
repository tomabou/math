import NR15.Flag.ShelfPick
import NR15.Flag.ProbeRow

/-! A numerical slot entry also determines which physical wire
addresses should be read when replaying the current chain. The two
logical functions below are proof witnesses only. -/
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


abbrev BasisAt (F : Type) (N : ℕ) := Fin N → Fin N → F
abbrev TagAt (N : ℕ) := Fin N → ℕ

def Describes (i : Fin N) (d : Ledger F N (Fin m)) (θ : d.Slot → Fin N)
    (u : Card) (ξ : BasisAt F N) (γ : TagAt N) :=
  (∀ j, ξ (θ j) = Ledger.touch i d j) ∧
  ∀ j, γ (θ (some j)) = Bundle.name u.1 j.val

def Printed (x : Cabinet F) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (g : ℕ) (i : Fin N) (u : Card) (Z : TagTree.Array) (n k : ℕ)
    (ξ : BasisAt F N) (γ : TagAt N) :=
  ∃ d : Ledger F N (Fin m), ∃ θ, Manifest x y s g i d u Z n k θ ∧ Describes i d θ u ξ γ

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    {ξ : BasisAt F N} {γ : TagAt N}

theorem Printed.grow (h : Printed x y s g i u Z n v ξ γ)
    (l : TagTree.Agrees Z Z' n) (a : n ≤ n') (b : v ≤ v') :
    Printed x y s g i u Z' n' v' ξ γ := by
  obtain ⟨d,θ,m,t⟩ := h
  exact ⟨_,_,m.grow l a b,t⟩

theorem Manifest.print (h : Manifest x y s g i d u Z n v θ) :
    ∃ ξ γ, Printed x y s g i u Z n v ξ γ := by
  have b := Function.leftInverse_invFun h.pos.inj
  let ξ : BasisAt F N := Ledger.touch i d ∘ Function.invFun θ
  let γ : TagAt N := extra 0 (fun j : Fin d.n => Bundle.name u.1 j.val) ∘ Function.invFun θ
  exact ⟨ξ,γ,d,θ,h,fun j => congrArg (Ledger.touch i d) (b j),fun j => congrArg
    (extra 0 (fun j : Fin d.n => Bundle.name u.1 j.val)) (b (some j))⟩

end NR15.Flag.Ordered
