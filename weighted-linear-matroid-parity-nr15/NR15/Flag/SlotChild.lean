import NR15.Flag.SlotBottom

/-! Identify the lower slot of any nontiny child. -/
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

include c

theorem identity (l : ↥(TF.Children z k)) :
    z.hubs.hub l.val ∈ Fold.Core b₀ a :=
  c.site.mpr (c.u.owner c.room l)

theorem opens (l : ↥(TF.Children z k)) (j : Fin N) (e : z.hubs.ofAxis j = l.val) :
    j ∈ Level.cell x (Fold.bot a+1) (z.hubs.hub l.val) :=
  (c.u.child c.room l j).mpr e

theorem lower (w : z.hubs.Broad l.val) :
    ∃ r : Fold.Slot x, Fold.Child b₀ a r ∧ Fold.hub b₀ r = z.hubs.hub l.val := by
  have h : IndexStack.wide (z.hubs.hub l.val)
      (Level.cell x (Fold.bot a+1) (z.hubs.hub l.val)) := by
    obtain ⟨i,j,y,r,q,t,g⟩ := w.two
    exact ⟨i,j,c.opens l i y,c.opens l j r,q,t,g⟩
  obtain ⟨r,m,_,q⟩ := Fold.child_exists (c.identity l) (c.u.enters c.room l) h
  exact ⟨r,m,q⟩

theorem splits (h : Fold.Child b₀ a a') :
    ∃ l : ↥(TF.Children z k), Fold.hub b₀ a' = z.hubs.hub l.val := by
  have m := Fold.home b₀ a'
  have t := c.site.mp (h.2 m)
  have w := Fold.in_body.mp m
  rw [h.1] at w
  obtain ⟨l,v⟩ := c.cover _ t
  exact ⟨l,Level.separate w (c.opens l _ v)⟩

theorem align (h : Fold.Child b₀ a a') (e : Fold.hub b₀ a' = z.hubs.hub l.val) :
    i ∈ Fold.Body b₀ a' ↔ z.hubs.ofAxis i = l.val := by
  rw [Fold.in_body,h.1,e,c.u.child c.room]

theorem large (h : Fold.Child b₀ a a') (e : Fold.hub b₀ a' = z.hubs.hub l.val) :
    z.hubs.Broad l.val := by
  have w : IndexStack.wide (Fold.hub b₀ a') (Level.cell x (Fold.top a') (Fold.hub b₀ a')) :=
    Fold.wide le_rfl (Fold.depth b₀ a')
  obtain ⟨i,j,o,t,r,d,q⟩ := w
  rw [e] at r d
  exact ⟨i,j,(c.align h e).mp (Fold.in_body.mpr o),
    (c.align h e).mp (Fold.in_body.mpr t),r,d,q⟩

end Bottom
end NR15.Flag.Ordered

