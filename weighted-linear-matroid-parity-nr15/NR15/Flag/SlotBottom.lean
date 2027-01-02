import NR15.Flag.PublicDyad
import NR15.Flag.SlotComplete

/-! Exact dictionary of child cells for a compressed bottom stage. -/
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

structure Bottom (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (A : Matrix (Fin N) (Fin N) F) (τ : Reprice.Task K N)
    (f : Fin m → K) (pay : Fin m → ℤ)
    (y : Publication F N (Fin m)) (T : Set H)
    (z : Layer R p s h P) (q : z.Tops → Tagged F (Fin N) (Fin m)) (k : H) : Prop where
  u : Release x A τ f pay y (Fold.bot a) T z q
  here : R.hub k = Fold.hub b₀ a
  room : Fold.bot a < Level.depth x (R.hub k).val

namespace Bottom
variable (c : Bottom b₀ a A τ f pay y T z q k)
include c

theorem live : k ∈ T := c.u.member c.room (by rw [c.here];exact Fold.wide (Fold.depth b₀ a) le_rfl)

theorem site : i ∈ Fold.Core b₀ a ↔ R.ofAxis i = k := by
  rw [Fold.in_core,← c.here];exact c.u.slice.agrees c.room.le

theorem cover (i : Fin N) (e : R.ofAxis i = k) :
    ∃ l : ↥(TF.Children z k), z.hubs.ofAxis i = l.val :=
  ⟨⟨_,(z.belongs i).trans e⟩,rfl⟩

theorem cell (l : ↥(TF.Children z k)) :
    i ∈ Fold.Cell b₀ a (z.hubs.hub l.val) ↔ z.hubs.ofAxis i = l.val := by
  rw [Fold.Cell,mem_filter,c.u.child c.room,c.site]
  exact and_iff_right_of_imp (fun h => (z.belongs i).symm.trans
    ((congrArg z.boss h).trans l.prop))

theorem centers :
    i ∈ Fold.Children b₀ a ↔ ∃ l : ↥(TF.Children z k), z.hubs.hub l.val = i := by
  rw [Fold.Children,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨j,m⟩
    obtain ⟨l,g⟩ := c.cover j (c.site.mp (mem_filter.mp m).1)
    exact ⟨l,Level.separate ((c.u.child c.room l j).mpr g) (mem_filter.mp m).2⟩
  rintro ⟨l,rfl⟩
  exact ⟨_,(c.cell l).mpr (z.hubs.own _)⟩

end Bottom
end NR15.Flag.Ordered

