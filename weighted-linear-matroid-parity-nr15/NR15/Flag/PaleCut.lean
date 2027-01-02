import NR15.Flag.PaleSorted

/-! Each peel depth occupies a single consecutive interval. -/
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

namespace Layout
variable (z₀ : Layout b₀ a I) {r l : Fin I.1}


def pin (z₀ : Layout b₀ a I) (r : Fin I.1) := (z₀.hit r).choose

theorem spec (r : Fin I.1) : Satellite b₀ a (z₀.pin r) ∧ I.2 r.val = (z₀.pin r).val :=
  (z₀.hit r).choose_spec

theorem realizes {i} (w : Satellite b₀ a i) : ∃ r, z₀.pin r = i := by
  obtain ⟨r,h⟩ := z₀.all _ w
  exact ⟨r,Fin.ext ((z₀.spec r).2.symm.trans h)⟩

theorem one : Function.Injective z₀.pin := by
  intro r l e
  exact z₀.inj r l ((z₀.spec r).2.trans ((congrArg Fin.val e).trans (z₀.spec l).2.symm))

def entry (z₀ : Layout b₀ a I) (r : Fin I.1) := gate b₀ a (z₀.pin r)
def cut (z₀ : Layout b₀ a I) (g : ℕ) :=
  (univ.filter (fun r => z₀.entry r ≤ g)).sup (fun r => r.val+1)
def spanAt (z₀ : Layout b₀ a I) (g : ℕ) := z₀.cut (g+1) - z₀.cut g

theorem increasing (w : r ≤ l) : z₀.entry r ≤ z₀.entry l :=
  z₀.sorted _ _ w _ _ (z₀.spec r).2 (z₀.spec l).2

theorem bounded (g : ℕ) : z₀.cut g ≤ I.1 := Finset.sup_le (fun r _ => r.isLt)

theorem under : r.val < z₀.cut g ↔ z₀.entry r ≤ g := by
  constructor
  · intro y
    by_contra! e
    exact y.not_ge (Finset.sup_le fun l v => by
      have h := (mem_filter.mp v).2
      have f : l < r := lt_of_not_ge (fun u => e.not_ge ((z₀.increasing u).trans h))
      exact f)
  intro h
  exact Finset.le_sup (f:=fun r : Fin I.1 => r.val+1) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem mono (g : ℕ) : z₀.cut g ≤ z₀.cut (g+1) := by
  apply Finset.sup_le
  intro r m
  exact z₀.under.mpr ((mem_filter.mp m).2.trans (Nat.le_succ _))

theorem seed : z₀.cut (bot a) = I.1 := by
  apply le_antisymm (z₀.bounded _)
  by_contra! e
  let r : Fin I.1 := ⟨_,e⟩
  exact (Nat.lt_irrefl _) ((z₀.under (r:=r)).mpr (limits (z₀.spec r).1.1).2)

theorem final : z₀.cut (top a) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro e
  let r : Fin I.1 := ⟨0,e.trans_le (z₀.bounded _)⟩
  exact (limits (z₀.spec r).1.1).1.not_ge ((z₀.under (r:=r)).mp e)

theorem width (g : ℕ) : z₀.cut g + z₀.spanAt g = z₀.cut (g+1) :=
  Nat.add_sub_of_le (z₀.mono g)

theorem layer : z₀.entry r = g+1 ↔ z₀.cut g ≤ r.val ∧ r.val < z₀.cut (g+1) := by
  rw [← not_lt,z₀.under,z₀.under]
  omega

end Layout
end Pale
end NR15.Flag.Ordered

