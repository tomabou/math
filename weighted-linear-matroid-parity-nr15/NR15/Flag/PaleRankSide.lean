import NR15.Flag.PaleSide

/-! The physical order of the newly added pairs induces a valid
strict extension of the previous ledger order. -/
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

include u start stop here stays z₀ in
theorem rank (i : Pair d b) :
    ∃ r : Fin (z₀.spanAt g), I.2 (z₀.cut g + r.val) = (z.hubs.hub (zoneOf i).val).val := by
  obtain ⟨l,e⟩ := z₀.realizes (current u start stop here stays (other i))
  have w : z₀.entry l = g+1 := by
    rw [Layout.entry,e]
    exact gate_eq u start stop here stays (other i)
  obtain ⟨r,c⟩ := z₀.layer.mp w
  refine ⟨⟨l.val-z₀.cut g,by unfold Layout.spanAt; omega⟩,?_⟩
  change I.2 (z₀.cut g + (l.val-z₀.cut g)) = _
  rw [Nat.add_sub_of_le r,(z₀.spec l).2,e]

include u start stop here stays z₀ tiny in
theorem ranked :
    ∃ o : RankedPairs d b (z₀.spanAt g),
      ∀ i, I.2 (z₀.cut g + (o.order i).val) = (z.hubs.hub (zoneOf i).val).val := by
  choose c v using (rank (d:=d) u start stop here stays z₀)
  have j : Function.Bijective c := by
    constructor
    · intro i j r
      have e : z.hubs.hub (zoneOf i).val = z.hubs.hub (zoneOf j).val := by
        apply Fin.ext; rw [← v,← v,r]
      exact side_unique tiny (Subtype.ext ((z.hubs.own _).symm.trans
        ((congrArg z.hubs.ofAxis e).trans (z.hubs.own _))))
    intro r
    have t := z₀.width g
    have y := z₀.bounded (g+1)
    let l : Fin I.1 := ⟨z₀.cut g + r.val,by omega⟩
    have g₀ : z₀.entry l = g+1 := z₀.layer.mpr (by dsimp [l];omega)
    obtain ⟨p,n,d₀⟩ := covered u start stop here stays (z₀.spec l).1 g₀
    obtain ⟨i,h₀⟩ := covers tiny p n
    let e : Fin I.1 := ⟨z₀.cut g + (c i).val,by omega⟩
    have k : e = l := by
      apply z₀.inj
      change I.2 (z₀.cut g + (c i).val) = _
      rw [v,h₀,d₀,(z₀.spec l).2]
    exact ⟨i,Fin.ext (Nat.add_left_cancel (congrArg Fin.val k))⟩
  exact ⟨⟨Equiv.ofBijective c j,single tiny⟩,v⟩

end Shift
end Pale
end NR15.Flag.Ordered

