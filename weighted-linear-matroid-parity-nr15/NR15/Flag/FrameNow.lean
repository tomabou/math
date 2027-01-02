import NR15.Flag.TinyStart
import NR53.LevelExtent

/-! Relate parallel drainage to the old cabinet directly by depth.
Each displayed part is the complete cell of the saved label, as
long as its depth lies in the corresponding stack. -/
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
variable {x : Cabinet F} {d e : ℕ} {j : Fin N}


structure Slice (x : Cabinet F) (d : ℕ) (R : Hubs D H) (p : Fin N → ℤ)
    (h : Fin N → Pile F) : Prop where
  size : ∀ i, (h i).2.1 = Level.depth x i.val - d
  past : ∀ i, d ≤ Level.depth x i.val → h i = Level.past x d i
  pin : ∀ i, d ≤ Level.depth x i.val → Level.label x i.val d = (Wedge.home R i).val
  whole : ∀ i j, R.ofAxis j = R.ofAxis i → d ≤ Level.depth x i.val → d ≤ Level.depth x j.val
  fee : startPrices h (Wedge.home R) p = leafPrice N x

namespace Slice
variable (v : Slice x d R p h)
    (a : Data A τ f pay R p s h P T)
    (r : R.ofAxis i = k) (b : d ≤ Level.depth x i.val)


theorem start (u : Stacked R x P) :
    Slice x 0 R (evalAt N x.1.1.1.2) (piles N x) := by
  refine ⟨fun i => rfl,fun i _ => rfl,fun i _ => u.root.data.hub i,
    fun _ _ _ _ => Nat.zero_le _,?_⟩
  rw [leafPrice,(printed u.root.data).1]

include v a in
theorem active (i : Fin N) : Drain.active R h (R.ofAxis i) ↔ d < Level.depth x i.val := by
  rw [opened a.saved a.depth,v.size]
  omega

include v r b in
theorem site : i ∈ Level.cell x d (R.hub k) := by
  refine ⟨b,?_⟩
  rw [v.pin i b,Wedge.home,r]

include v r b in
theorem cell : grove R k = Level.cell x d (R.hub k) := by
  ext j
  change R.ofAxis j = k ↔ _
  constructor
  · intro w
    exact v.site w (v.whole i j (w.trans r.symm) b)
  intro w
  have h := (v.pin j w.1).symm.trans w.2
  exact (R.own _).symm.trans ((congrArg R.ofAxis (Fin.ext h)).trans (R.own _))

end Slice
end NR15.Flag.Ordered
