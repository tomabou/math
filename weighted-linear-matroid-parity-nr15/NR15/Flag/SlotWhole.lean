import NR15.Flag.SlotSelect
import NR15.Flag.SlotBounds

/-! The slot has a full set of input cells. Their color-preserving
physical representatives are used only in the dimension proof. -/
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


def tip (l : ↥(TF.Children z k)) := z.hubs.hub l.val
def name (l : ↥(TF.Children z k)) := (tip l).val

theorem unique : Function.Injective (tip (z:=z) (k:=k)) := by
  intro i j h
  exact Subtype.ext ((z.hubs.own _).symm.trans
    ((congrArg z.hubs.ofAxis h).trans (z.hubs.own _)))

theorem distinguish : Function.Injective (name (z:=z) (k:=k)) :=
  Fin.val_injective.comp unique

include c r
theorem listed :
    DNS.Stack.Lists (Fold.children (Fold.Panel.lists M a.val))
      (DNS.names (name (z:=z) (k:=k))) := by
  have h : (Fold.Children r.sound a).image Fin.val = DNS.names (name (z:=z) (k:=k)) := by
    ext i
    simp only [DNS.names,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,m,rfl⟩
      obtain ⟨l,rfl⟩ := c.centers.mp m
      exact ⟨l,rfl⟩
    rintro ⟨l,rfl⟩
    exact ⟨_,c.centers.mpr ⟨l,rfl⟩,rfl⟩
  rw [← h]; exact (r.more a).children

include children
theorem read (l) :
    (C l).Valid (q l.val) (tip l) (Drain.before R p h) s ∧
    (C l).Ranked (q l.val) (tip l) :=
  AtCell.retrieve r.sound.own r.sums c.u.outer c.u.next (children l)

theorem nontiny (l) : 0 < (C l).n := by
  obtain ⟨t,b⟩ := z.hubs.exists_tip l.val
  have n : z.hubs.tip t ≠ z.hubs.hub l.val := b ▸ z.hubs.diff t
  rw [Ledger.length (c.u.calendar.data.saved.shape c.u.calendar.data.odd)
    c.u.calendar.labels.1.forgetful (read r c children l).1]
  exact card_pos.mpr ⟨z.hubs.tip t,by simp [Ledger.arms,show z.hubs.ofAxis (z.hubs.tip t) = l.val from b,n]⟩

end Bottom
end NR15.Flag.Ordered

