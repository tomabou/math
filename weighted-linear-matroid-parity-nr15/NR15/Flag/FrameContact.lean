import NR15.Flag.FrameWage

/-! The old stack contains every physical contact and probe needed
by the exact-coordinate implementation. This read skips every
intervening unary history. -/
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


namespace Slice
variable (v : Slice x d R p h)
    (a : Data A τ f pay R p s h P T)
    (r : R.ofAxis i = k) (b : d ≤ Level.depth x i.val)


def inside (x : Cabinet F) (d i j : ℕ) := edge (Pile.top (pileAt x d i)).2.2.2 i j

def trial (x : Cabinet F) (d i : ℕ) :=
  (if i = Level.label x i d then (1:F) else 0) + scalar x d i

include v a in
theorem entry (z : Layer R p s h P) (u : d < Level.depth x i.val)
    (r : R.ofAxis i = R.ofAxis j) :
    inside x d i.val j.val = z.K i j := by
  rw [inside,v.pile (Nat.le_of_succ_le u),Peel.K,Matrix.of_apply,ite_eq_left r]
  exact ((z.valid _).popped ((v.active a _).mpr u)).points.entry _ rfl _ r.symm

include v a r in
theorem source (z : Layer R p s h P) (u : d < Level.depth x i.val) :
    trial x d i.val = Shadow.raw z k (axis F i) := by
  rw [trial,v.pin _ (Nat.le_of_succ_le u),v.coeff a z u,Shadow.raw,LinearMap.comp_apply,z.shear.entry]
  by_cases e : i = R.hub k
  · simp [Wedge.home,e,coord,axis,R.own]
  simp [coord,axis,Wedge.home,r,Fin.val_inj,e,Ne.symm e]

end Slice
end NR15.Flag.Ordered
