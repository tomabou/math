import NR15.Flag.SlotChild

/-! A preferred child always contains an arm distinct from the
parent pivot, including a unary heavy step. -/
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
variable (c : Bottom b₀ a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}


def Viable (z : Layer R p s h P) (k : H) (b : ↥(TF.Children z k)) :=
  ∃ i, i ∈ stems z b.val ∧ i ≠ R.hub k

def Best (b₀ : Level.Sound N x) (a : Fold.Slot x) (z : Layer R p s h P)
    (k : H) (b : ↥(TF.Children z k)) :=
  Viable z k b ∧ ∀ a', Fold.Heavy b₀ a a' → Fold.hub b₀ a' = z.hubs.hub b.val

theorem thick (v : z.hubs.Broad b.val) : Viable z k b := by
  obtain ⟨i,j,p,q,r,t,e⟩ := v.two
  by_cases m : i = R.hub k
  · exact ⟨j,⟨q,t⟩,e.symm.trans_eq m⟩
  exact ⟨i,⟨p,r⟩,m⟩

include c
theorem choice : ∃ b, Viable z k b := by
  by_contra! bad
  obtain ⟨b,v⟩ := c.cover _ (R.own k)
  have one (l : ↥(TF.Children z k)) : l = b := by
    obtain ⟨t,y⟩ := z.hubs.exists_tip l.val
    have diff : z.hubs.tip t ≠ z.hubs.hub l.val := y ▸ z.hubs.diff t
    have h : z.hubs.tip t = R.hub k :=
      Classical.byContradiction (fun e => bad l ⟨_,⟨y,diff⟩,e⟩)
    exact Subtype.ext (show l.val = b.val from y.symm.trans
      ((congrArg z.hubs.ofAxis h).trans v))
  have thick₀ : IndexStack.wide (R.hub k)
      (Level.cell x (Fold.bot a) (R.hub k)) := by
    rw [c.here];exact Fold.wide (Fold.depth b₀ a) le_rfl
  apply bad b
  apply thick
  refine ⟨lift_wide thick₀ (c.u.slice.resident c.room.le) ?_ _⟩
  intro i y
  obtain ⟨l,w⟩ := c.cover _ ((c.u.slice.agrees c.room.le).mp y)
  exact w.trans (congrArg Subtype.val (one l))

theorem side (v : Best b₀ a z k b)
    (e : z.hubs.ofAxis i = l.val) (g : l ≠ b) : i ∈ Fold.Light b₀ a := by
  refine mem_filter.mpr ⟨Fold.shrink _ _ (mem_filter.mp ((c.cell l).mpr e)).1,?_⟩
  intro r m t
  exact g (Subtype.ext (e.symm.trans ((c.align m.1 (v.2 r m)).mp t)))

theorem pale (v : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) : i ∈ Fold.Light b₀ a := by
  obtain ⟨h,n⟩ := mem_sdiff.mp v
  exact mem_filter.mpr ⟨h,fun _ m y => n (m.1.2 y)⟩

end Bottom
end NR15.Flag.Ordered

