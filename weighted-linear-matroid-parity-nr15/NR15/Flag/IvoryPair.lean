import NR15.Flag.AuxMatch
import NR15.Flag.PaleSide
import NR15.Flag.PaleDone

/-! Reindexing a side pair of a pale attachment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



namespace Ivory
open NR15.Flag.Ordered.Pale
variable [Fintype U] [Fintype U'] {I : ChildrenAt z k ≃ ChildrenAt z' k'} {u : ChildrenAt z k}
  (same : ∀ i, Cloned σ (d i) (d' (I i)))

include same in
theorem nonempty (i : ChildrenAt z k) (j : (d i).Slot)
    (m : j ≠ unit d i) : translate (same i) j ≠ unit d' (I i) :=
  fun e => m ((translate (same i)).injective e)

def change (same : ∀ i, Cloned σ (d i) (d' (I i))) (r : Pair d u) : Pair d' (I u) :=
  ⟨⟨I (zoneOf r),⟨translate (same (zoneOf r)) (Pale.pick r),
    nonempty same _ _ r.val.2.prop⟩⟩, I.injective.ne r.prop⟩

include same

theorem at_zone (r : Pair d u) : zoneOf (change same r) = I (zoneOf r) := rfl

theorem at_pick (r : Pair d u) :
    Pale.pick (change same r) = translate (same (zoneOf r)) (Pale.pick r) := rfl

theorem back (tiny : ∀ i : ChildrenAt z k, i ≠ u → (d i).n = 1) :
    Function.Bijective (change same (u:=u)) := by
  have low (j : ChildrenAt z' k') (g : j ≠ I u) : (d' j).n = 1 := by
    obtain ⟨i,rfl⟩ := I.surjective j
    exact (same i).width.symm.trans (tiny _ (fun e => g (congrArg I e)))
  constructor
  · intro g h e
    exact Shift.side_unique tiny (I.injective (congrArg zoneOf e))
  intro r
  obtain ⟨i,m⟩ := I.surjective (zoneOf r)
  obtain ⟨j,v⟩ := Shift.covers tiny i (fun t => other r (m.symm.trans (congrArg I t)))
  exact ⟨j,Shift.side_unique low ((congrArg I v).trans m)⟩

def cross (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (tiny : ∀ i : ChildrenAt z k, i ≠ u → (d i).n = 1) :
    Pair d u ≃ Pair d' (I u) := Equiv.ofBijective (change same) (back same tiny)

end Ivory
end NR15.Flag.Aux
