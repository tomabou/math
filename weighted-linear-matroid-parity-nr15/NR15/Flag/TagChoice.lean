import NR15.Flag.BundleShown
import NR15.Flag.TagGraft

/-! A single selected child slot represents each touched input arm.
In particular the child set is free of repetitions. -/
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


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}

open NR15.Root.Flag Wires

variable {a : ∀ i, (d i).Slot} {B : Finset (Cells d)}
    (u : pins (post d) (address d) (select (unit d) a) = B)

def tagsOf (i : Cells d) := named d i.1 i.2
def usedChild (i : Cells d) := i.1

include u

theorem members (i : Cells d) :
    i ∈ touched (post d) B ↔ i.2 = a i.1 ∧ i.2 ≠ unit d i.1 := by
  rw [touched,mem_filter,← u,Axes.mem]
  rcases i with ⟨j,l⟩
  constructor
  · rintro ⟨⟨v,h,t|t⟩,p⟩
    · exact (p (by rw [t];rfl)).elim
    obtain ⟨v,y⟩ := v
    obtain rfl := congrArg Sigma.fst t
    have r : l = y.val := (Sigma.mk.inj t).2.eq
    exact ⟨r.trans ((mem_select ..).mp h),r.symm ▸ y.prop⟩
  rintro ⟨e,q⟩
  exact ⟨⟨⟨j,⟨l,q⟩⟩,(mem_select ..).mpr e,.inr rfl⟩, fun t => q (Sigma.mk.inj t.symm).2.eq⟩

theorem owner_unique :
    Set.InjOn (usedChild (d:=d)) (touched (post d) B) := by
  rintro ⟨i,x⟩ m ⟨j,y⟩ n e
  change i = j at e
  subst j
  exact congrArg (Sigma.mk i) (((members u _).mp m).1.trans ((members u _).mp n).1.symm)

theorem tags :
    (touched (post d) B).biUnion (tagsOf (d:=d)) = sum (named d) a := by
  ext l
  constructor
  · intro t
    obtain ⟨i,b,r⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨i.1,mem_univ _,((members u _).mp b).1 ▸ r⟩
  intro t
  obtain ⟨i,_,r⟩ := mem_biUnion.mp t
  have q : a i ≠ unit d i := by
    intro y; rw [y] at r; exact notMem_empty _ r
  exact mem_biUnion.mpr ⟨⟨i,a i⟩,(members u _).mpr ⟨rfl,q⟩,r⟩

end TF
end NR15.Flag.Ordered
