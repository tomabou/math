import NR15.Flag.SlotWhole
import NR15.Flag.BundleHeavy

/-! The child decks are a partition of the physical core, with
an independent representative axis for every arm. -/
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

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}


variable [Fintype U] {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    (children : ∀ l, AtCell x y s (Fold.bot a + 1) (z.hubs.hub l.val) (C l))
    (best : Best r.sound a z k b)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)


structure Assignment (C : ↥(TF.Children z k) → Ledger F N (Fin m))
    (v : TF.Cells C → Fin N) : Prop where
  inj : Function.Injective v
  cover : ∀ i, R.ofAxis i = k → ∃ j, v j = i
  home : ∀ j, z.hubs.ofAxis (v j) = j.1.val
  hue : ∀ j, s (v j) = TF.tones C j

include r c children in
theorem assign : ∃ v, Assignment C v := by
  choose v h₀ using fun l => (read r c children l).1.matching
  let w : TF.Cells C → Fin N := fun j => v j.1 j.2
  have u (j : TF.Cells C) : z.hubs.ofAxis (w j) = j.1.val :=
    (h₀ j.1).belongs c.u.calendar (read r c children j.1).1 j.2
  refine ⟨w,?_,?_,u,?_⟩
  · rintro ⟨j,i⟩ ⟨l,a⟩ m
    have e : j = l := Subtype.ext ((u ⟨j,i⟩).symm.trans
      ((congrArg z.hubs.ofAxis m).trans (u ⟨l,a⟩)))
    subst l
    exact congrArg (Sigma.mk j) ((h₀ j).inj m)
  · intro i g
    obtain ⟨l,n⟩ := c.cover i g
    obtain ⟨j,f⟩ := (h₀ l).all c.u.calendar (read r c children l).1 i n
    exact ⟨⟨l,j⟩,f⟩
  rintro ⟨j,_|i⟩
  · exact congrArg s (h₀ j).pivot
  exact (children j).valid.hues _ _ ((h₀ j).nonzero i)

variable {v : TF.Cells C → Fin N} (g₀ : Assignment C v)
include g₀ r c

theorem Assignment.inside (j) : v j ∈ Fold.Core r.sound a :=
  c.site.mpr ((z.belongs _).symm.trans ((congrArg z.boss (g₀.home j)).trans j.1.prop))

theorem Assignment.size : Fintype.card (TF.Cells C) = #(Fold.Core r.sound a) := by
  have e : univ.image v = Fold.Core r.sound a := by
    ext i; rw [mem_image]
    exact ⟨by rintro ⟨j,_,rfl⟩;exact g₀.inside r c j,
      fun g => by
        obtain ⟨j,q⟩ := g₀.cover _ (c.site.mp g)
        exact ⟨j,mem_univ _,q⟩⟩
  rw [← e,card_image_of_injective _ g₀.inj,card_univ]

include white in
theorem Assignment.black (j) (e : TF.charcoal C j = true) : (v j).val < Level.count x := by
  by_contra! t
  have y := (g₀.hue j).trans (of_decide_eq_true e : TF.tones C j = 1)
  rw [white _ t] at y
  norm_num at y

end Bottom
end NR15.Flag.Ordered

