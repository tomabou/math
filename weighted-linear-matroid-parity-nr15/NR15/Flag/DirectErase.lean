import NR15.Flag.DirectDrop
import NR15.Flag.PaleComplete
import NR15.Flag.IssueIntervals

/-! Zero the old physical pivot before reading a ledger. The
subsequent pivot wire is a new coordinate. The evaluation
identity holds for every linear probe, including probes that
read the pivot before or after the stage. -/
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


namespace Direct
open TF NR15.Root.Flag
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    {φ : Dual F (Fin N → F)}
    (skip : φ (axis F (R.hub k)) = 0)
    {r : Report d}
    {label : Fin r.seq.length → Finset L}


def erase (i : Fin N) (φ : Dual F (Fin N → F)) :=
  φ.comp (Pale.removeStem F i)

theorem at_pivot (i : Fin N) : erase i φ (axis F i) = 0 := by
  rw [erase,LinearMap.comp_apply,Pale.stops,map_zero]

theorem intact {x : Fin N → F} (u : x i = 0) : erase i φ x = φ x := by
  rw [erase,LinearMap.comp_apply,Pale.keeps u]

theorem reads (i j : Fin N) :
    erase i φ (axis F j) = if j = i then 0 else φ (axis F j) := by
  split
  next e => rw [e,at_pivot]
  next e => exact intact (by simp [axis,Ne.symm e])

include good odd forgetful in
theorem issued {v : Revision r}
    (b : (adjustedLedger z k (coords d) r.seq v.cols r.tint r.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)
    (j : Fin r.seq.length) :
    φ ((adjustedLedger z k (coords d) r.seq v.cols r.tint r.price label).column j) =
      (erase (R.hub k) φ ∘ coords d) ⬝ᵥ v.cols j := by
  rw [← read good odd forgetful (at_pivot _)]
  exact (intact (φ:=φ) (x:=(adjustedLedger z k (coords d) r.seq
    v.cols r.tint r.price label).column j) (b.pack.free (some j))).symm

end Direct
end NR15.Flag.Ordered
