import NR15.Flag.PublicCells
import NR15.Flag.PublicView
import NR15.Flag.OrderedPhysical

/-! Filter the split contacts and the motion trial at the raw-axis
level, before pulling any row through a replay plan. -/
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


namespace Probe
open NR15.Tier.Fold
abbrev Bank (F : Type) := Cabinet F × Grid F
def trialAt (w : Bank F) (g j i : ℕ) :=
  if Slice.wage w.1 (g+1) j = Slice.wage w.1 (g+1) i then Slice.trial w.1 g i else 0

def pairAt (w : Bank F) (g i j : ℕ) :=
  if Level.label w.1 i (g+1) = Level.label w.1 j (g+1) then 0 else
    if Slice.wage w.1 (g+1) i + Slice.wage w.1 (g+1) j = 0
    then edgeAt (Level.count w.1) w.2 i j else 0

structure Known (w : Bank F) (x : Cabinet F) (N : ℕ) : Prop where
  thin : w.1 = Uncut.thin x
  full : Full N x w.2
  sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val)
  own : Level.Own x N

variable {w : Bank F} (r : Known w x N)
    (t₀ : g < Level.depth x (R.hub k).val)
    (m : i ∈ Level.cell x g (R.hub k))
    (l : j ∈ Level.cell x g (R.hub k))

include u r t₀ m
theorem trial_read : trialAt w g (R.hub k).val i.val = trial z k (axis F i) := by
  have a := (u.slice.agrees t₀.le).mp m
  have b := u.below t₀ _ a
  have v : axis F i ∈ zone F (grove R k) := atom a
  have c : solid (Drain.before R p h) (Drain.before R p h i) (axis F i) := by
    intro j n
    by_cases t : j = i
    · rw [t]
    exact (n (by simp [axis,t])).elim
  rw [trialAt,r.thin,thin_wage,thin_wage,thin_trial,
    u.slice.source u.data a z b,u.outer.price t₀ r.sums r.own,
    u.outer.price b r.sums r.own,Shadow.read z v c]

include l
theorem pair_read :
    pairAt w g i.val j.val = (contact z).val (axis F i) (axis F j) := by
  have a := u.below t₀ _ ((u.slice.agrees t₀.le).mp m)
  have b := u.below t₀ _ ((u.slice.agrees t₀.le).mp l)
  have q : R.ofAxis i = R.ofAxis j :=
    (u.slice.parent m).trans (u.slice.parent l).symm
  rw [pairAt,r.thin,thin_label,thin_count,thin_wage,thin_wage]
  split
  next t =>
    have f : z.hubs.ofAxis i = z.hubs.ofAxis j := by
      have c := (u.outer.pin i a).symm.trans (t.trans (u.outer.pin j b))
      exact (z.hubs.own _).symm.trans ((congrArg z.hubs.ofAxis (Fin.ext c)).trans (z.hubs.own _))
    exact (TF.local_zero f).symm
  next t =>
    rw [r.full.inner g i j a b (m.2.trans l.2.symm) t,
      u.slice.entry u.data z a q,u.outer.price a r.sums r.own,
      u.outer.price b r.sums r.own,contact_axis]

end Probe
end NR15.Flag.Ordered

