import NR15.Flag.OrderedWash
import NR15.Flag.OrderedProject

/-! Per-cell external and local contact extraction. Neither a dense
product matrix nor an expanded support for every entry is needed. -/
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

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (clean : NoInside R D.B) (a : Remote B E z.hubs)

include good odd forgetful in
theorem cell (i : Cells d) :
    coords d i ∈ zone F (grove z.hubs i.1.val) := by
  rcases i with ⟨b,_|j⟩
  · exact atom (z.hubs.own b.val)
  exact zone_iff.mpr fun t u =>
    (Ledger.inside (z.loaded.shape odd) forgetful (good b) j t u).1

include good odd forgetful in
theorem zone_cell (i : Cells d) : coords d i ∈ Area :=
  individual (fun t h => (z.belongs t).symm.trans
    ((congrArg z.boss h).trans i.1.prop)) (cell good odd forgetful i)

include good odd forgetful in
theorem entry (i : Cells d) :
    TF.start d i =
      if P₀ (R.hub k) = wages d i then raw z k (coords d i) else 0 :=
  read z (zone_cell good odd forgetful i) (rates good i)

include good odd forgetful clean a in
theorem read_cell (i j : Cells d) :
    input d i j =
      if post d i = post d j then 0 else
        if wages d i + wages d j = 0 then
          B.val (E (coords d i)) (E (coords d j)) else 0 := by
  split
  next t =>
    have b := congrArg Sigma.fst t
    have same : i.1.val = j.1.val := congrArg Subtype.val b
    apply inside_zero
    intro l u o v
    exact (zone_iff.mp (cell good odd forgetful i) l u).trans
      (same.trans (zone_iff.mp (cell good odd forgetful j) o v).symm)
  next t =>
    have diff : i.1.val ≠ j.1.val := fun u => t (congrArg (fun b => Sigma.mk b
      (none : (d b).Slot)) (Subtype.ext u))
    exact contact clean a i.1.prop j.1.prop diff (cell good odd forgetful i)
      (cell good odd forgetful j) (rates good i) (rates good j)

end Shadow
end NR15.Flag.Ordered
