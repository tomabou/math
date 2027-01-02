import NR15.Flag.FrameNow

/-! One parallel opening, including the case of parts that have
already reached the end of their physical stack. -/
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


include v a in
theorem lower (z : Layer R p s h P) :
    Slice x (d+1) z.hubs (Drain.before R p h) z.pile := by
  constructor
  · intro i
    rw [Peel.pile]
    by_cases t : Drain.active R h (R.ofAxis i)
    · rw [ite_eq_left t]
      change (h i).2.1 - 1 = _
      rw [v.size,Nat.sub_sub]
    rw [ite_eq_right t]
    change (h i).2.1 = _
    rw [v.size]
    have := mt (v.active a i).mpr t
    omega
  · intro i t
    rw [Peel.pile,ite_eq_left ((v.active a i).mpr t),Level.past_lower]
    change Pile.pop (h i) = Pile.pop (Level.past x d i)
    rw [v.past i (Nat.le_of_succ_le t)]
  · intro i t
    rw [← Level.next_label,← v.past i (Nat.le_of_succ_le t)]
    exact ((z.valid _).popped ((v.active a i).mpr t)).points.head i rfl
  · intro i j h t
    have w : R.ofAxis j = R.ofAxis i :=
      (z.belongs _).symm.trans ((congrArg z.boss h).trans (z.belongs _))
    apply (v.active a j).mp
    rw [w]
    exact (v.active a i).mpr t
  rw [previous z,v.fee]

end Slice
end NR15.Flag.Ordered
