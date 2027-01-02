import NR15.Flag.Publication

/-! Relate each bottom split to the distinct physical cells at the
next depth. -/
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



variable {y : Publication F N L} {d : Ledger F N L}
  (u : Release x A τ f pay y g T z q)
  (own : Level.Own x N)
  (sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))


namespace Slice
variable (v : Slice x g R p h)
include v

theorem identifies (a : i ∈ Level.cell x g j) : R.hub (R.ofAxis i) = j :=
  Fin.ext ((v.pin i a.1).symm.trans a.2)

theorem parent (a : i ∈ Level.cell x g j) : R.ofAxis i = R.ofAxis j :=
  (R.own _).symm.trans (congrArg R.ofAxis (v.identifies a))

theorem resident (t : g ≤ Level.depth x (R.hub k).val) :
    R.hub k ∈ Level.cell x g (R.hub k) := v.site (R.own k) t

theorem agrees (t : g ≤ Level.depth x (R.hub k).val) :
    i ∈ Level.cell x g (R.hub k) ↔ R.ofAxis i = k := by
  rw [← v.cell (R.own k) t]; rfl

end Slice

namespace Release
include u

theorem outer : Slice x (g+1) z.hubs (Drain.before R p h) z.pile := u.slice.lower u.data z

theorem same (m : j ∈ Level.cell x g j) : R.hub (R.ofAxis j) = j :=
  u.slice.identifies m

variable (t₀ : g < Level.depth x (R.hub k).val)
include t₀

theorem member (w : Packing.IndexStack.wide (R.hub k) (Level.cell x g (R.hub k))) :
    k ∈ T := by
  apply u.all k
  rw [← u.slice.cell (R.own k) t₀.le] at w
  exact ⟨w⟩

theorem below (i : Fin N) (r : R.ofAxis i = k) : g+1 ≤ Level.depth x i.val :=
  (u.slice.active u.data _).mp (by
    rw [r]
    have h := (u.slice.active u.data _).mpr t₀
    rwa [R.own] at h)

theorem owner (l : ↥(TF.Children z k)) : R.ofAxis (z.hubs.hub l.val) = k := by
  rw [← z.belongs,z.hubs.own]; exact l.prop

theorem enters (l : ↥(TF.Children z k)) :
    z.hubs.hub l.val ∈ Level.cell x (g+1) (z.hubs.hub l.val) :=
  u.outer.resident (u.below t₀ _ (u.owner t₀ l))

theorem child (l : ↥(TF.Children z k)) (j : Fin N) :
    j ∈ Level.cell x (g+1) (z.hubs.hub l.val) ↔ z.hubs.ofAxis j = l.val :=
  u.outer.agrees (u.enters t₀ l).1

theorem beneath (l : ↥(TF.Children z k)) :
    Level.cell x (g+1) (z.hubs.hub l.val) ⊆ Level.cell x g (R.hub k) := by
  intro j a
  have r := (u.child t₀ l j).mp a
  rw [u.slice.agrees t₀.le,← z.belongs,r]
  exact l.prop

theorem reach (m : i ∈ Level.cell x g (R.hub k)) :
    ∃ l : ↥(TF.Children z k), i ∈ Level.cell x (g+1) (z.hubs.hub l.val) := by
  have r := (u.slice.agrees t₀.le).mp m
  have t : z.hubs.ofAxis i ∈ TF.Children z k := (z.belongs i).trans r
  exact ⟨⟨_,t⟩,(u.child t₀ _ i).mpr rfl⟩

end Release
end NR15.Flag.Ordered


