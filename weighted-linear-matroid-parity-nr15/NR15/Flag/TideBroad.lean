import NR15.Flag.Tide
import NR15.Flag.AuxNode
import NR53.InitLabPeriodBroad

/-! In an opened frame every positive occurrence is represented
in the public directory. Singleton leaves are physical axes. -/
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
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open Pale
variable {a : Alt A} {Y Y' : Publication F N L} {E E' : Pullback F N}


open NR53.Branched.Rescan.Period NR53.Packing
variable [DecidableEq F]
    (p₀ : Level.Sound N x)
    (b : Bound.Broad N x)
    (w : Tide x A τ f pay s Y a E 0)
    (u : Growing N x 0)

include w in
theorem Tide.agree (m : i ∈ Level.cell x g j) :
    g < Level.depth x i.val ↔ g < Level.depth x j.val := by
  constructor
  · intro h
    obtain ⟨U,H,v,D,R,p,h₁,P,T,z,q,r₀,_⟩ := w.step g (Nat.zero_le _) ⟨i,h⟩
    rw [← r₀.slice.active r₀.data,← r₀.slice.parent m]
    exact (r₀.slice.active r₀.data _).mpr h
  intro h
  obtain ⟨U,H,v,D,R,p,h₁,P,T,z,q,r₀,_⟩ := w.step g (Nat.zero_le _) ⟨j,h⟩
  rw [← r₀.slice.active r₀.data,r₀.slice.parent m]
  exact (r₀.slice.active r₀.data _).mpr h

include w
include p₀ b u in
theorem Tide.exact (i : Fin N) : Level.extent x i.val = Level.depth x i.val := by
  suffices h : ∀ g, g < Level.extent x i.val ↔ g < Level.depth x i.val by
    exact le_antisymm (le_of_not_gt (fun u => (lt_irrefl _ ((h _).mp u))))
      (le_of_not_gt (fun u => (lt_irrefl _ ((h _).mpr u))))
  intro g
  rw [Level.extent_iff p₀,Level.big_iff p₀]
  constructor
  · rintro ⟨e,k⟩
    rw [Level.area p₀ e] at k
    exact (w.agree (Level.location p₀ e)).mpr (u g (Nat.zero_le _) _ k)
  intro h
  have l := Level.location p₀ h.le
  have o := ((Level.layers p₀.own p₀.order g).tree _ ⟨_,l⟩).here
  rw [Level.area p₀ h.le]
  exact ⟨h.le,wide_of_shape o (b _ _ o ((w.agree l).mp h))⟩

include p₀ b in
theorem Tide.fixed (m : i ∈ Level.cell x g j)
    (n : ¬ IndexStack.wide j (Level.cell x g j)) : E g (axis F i) = axis F i := by
  apply w.stop _ (Nat.zero_le _)
  by_contra! a
  have o := ((Level.layers p₀.own p₀.order g).tree _ ⟨_,m⟩).here
  exact n (wide_of_shape o (b _ _ o ((w.agree m).mp a)))

end NR15.Flag.Ordered

