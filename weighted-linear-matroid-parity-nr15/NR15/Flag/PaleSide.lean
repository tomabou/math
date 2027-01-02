import NR15.Flag.PaleShift
import NR15.Flag.PaleSeed
import NR15.Flag.OrderedWing

/-! Every side child contributes one slot besides its hub. -/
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



open NR53.Packing NR15.Tier NR15.Tier.Fold NR15.Run
namespace Pale
variable [DecidableEq F] {a : Fold.Slot x} {b₀ : Level.Sound N x}
  {w : Cabinet F × Fold.Lists} {I : Ids}

variable {y : Publication F N L}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)}
  (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)

variable [Fintype U] [Fintype L]
  {d : ↥(TF.Children z k) → Ledger F N L}
  (tiny : ∀ j : ↥(TF.Children z k), j ≠ b → (d j).n = 1)

namespace Shift

include tiny in
theorem side_unique : Function.Injective (zoneOf (seed:=TF.unit d) (m:=b)) := by
  rintro ⟨⟨j,l⟩,m⟩ ⟨⟨k,t⟩,w⟩ e
  change j = k at e
  subst k
  have y : TF.index d j l = TF.index d j t := by
    have g := tiny j m
    exact Fin.ext (by omega)
  have r : l = t := (TF.pick_index d j l).symm.trans
    ((congrArg (TF.pick d j) y).trans (TF.pick_index d j t))
  subst t
  rfl

include tiny in
theorem covers (l : ↥(TF.Children z k)) (w : l ≠ b) : ∃ i : Pair d b, zoneOf i = l :=
  ⟨⟨⟨l,TF.pick d l ⟨0,by rw [tiny l w]; decide⟩⟩,w⟩,rfl⟩

include tiny in
theorem single : Function.Bijective (Pale.post (seed:=TF.unit d) b) := by
  constructor
  · rintro (_|i) (_|j) g
    · rfl
    · exact (other j g.symm).elim
    · exact (other i g).elim
    exact congrArg some (side_unique tiny g)
  intro l
  by_cases e : l = b
  · exact ⟨none,e.symm⟩
  obtain ⟨i,r⟩ := covers tiny l e
  exact ⟨some i,r⟩

end Shift
end Pale
end NR15.Flag.Ordered

