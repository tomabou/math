import NR15.Flag.EntryChoice

/-! The unprocessed identifiers use the fixed lower-level frontier. -/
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
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

theorem support_tip (o : TF.Cells C) :
    TF.coords C o = Ledger.touch (tip o.1) (C o.1) o.2 := rfl

include r c mounted

theorem below_one (e : ¬z.hubs.Broad l.val) (j)
    (o : θ₀ l j ∈ Fold.Body r.sound a') (p : Fold.Child r.sound a a') : False := by
  have y := Fold.in_body.mp o
  rw [p.1] at y
  exact e (c.large p (Level.separate y ((mounted l).pos.inside _)))

theorem in_core (o : TF.Cells C) :
    placeOf θ₀ o ∈ Fold.Core r.sound a :=
  (mem_filter.mp ((c.cell _).mpr (situate r c mounted o))).1

include link past
theorem default_wire (e : held (b₁) (name o.1) ≠ true) :
    placeOf θ₀ o ∈ Fold.Light r.sound a ∧
    ψ (placeOf θ₀ o) = TF.coords C o := by
  have m := in_core r c mounted o
  have g : placeOf θ₀ o ∈ Fold.Light r.sound a := by
    refine mem_filter.mpr ⟨Fold.shrink _ _ m,?_⟩
    intro a' y h
    have p := Fold.in_body.mp h
    rw [y.1.1] at p
    exact e ((held_eq r c).mpr ⟨a',y,Level.separate p ((mounted o.1).pos.inside _)⟩)
  refine ⟨g,?_⟩
  by_cases h : z.hubs.Broad o.1.val
  · obtain ⟨a',f,t⟩ := c.lower h
    have b : placeOf θ₀ o ∈ Fold.Body r.sound a' :=
      (c.align f t).mpr (situate r c mounted o)
    have v : ¬Fold.Heavy r.sound a a' := fun s => (mem_filter.mp g).2 a' s b
    rw [past.below _ f v _ b]
    exact ((link o.1).1 _ f t).1 _
  have w : ¬∃ a', Fold.Child r.sound a a' ∧ placeOf θ₀ o ∈ Fold.Body r.sound a' :=
    fun ⟨_,t,l⟩ => below_one r c mounted h o.2 l t
  rw [past.tiny _ m w]
  exact ((link o.1).2 h o.2).symm

end Bottom
end NR15.Flag.Ordered
