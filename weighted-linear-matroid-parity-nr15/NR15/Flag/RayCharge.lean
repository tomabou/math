import NR15.Flag.RibbonFinal
import NR15.Flag.RayPath
/-! Read the two prices of a marked passage in public heights. -/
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


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open NR15.Flag.Pf.Tag.Setting
namespace Retire
open TF



open NR15.Flag.Aux
variable [Fintype U] [Fintype L]
    {B : Finset L} {d : ChildrenAt z k → Ledger F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (b : ChildrenAt z k)
local notation "main₀" => (R.hub k)
local notation "old₀" => (z.hubs.hub (Subtype.val b))
local notation "own₀" => (Drain.owners z.hubs τ f)
local notation "all₀" => (portion x τ f B g main₀)
local notation "some₀" => (portion x τ f B (g+1) old₀)


local notation "parent₀" => (Recover.restore z.split q z.boss P)

variable (w : Witness Y x τ f B g (R.hub k))
    (v : Witness Y x τ f B (g+1) (z.hubs.hub b.val))


open Pale

include r
theorem moves (mark : (some₀).Nonempty)
    (free : (all₀).card - (some₀).card = 0) (t : ℤ) :
    Price.Move (wageOn N x (g+1) old₀ + t) (Price.weight (wageOn N x (g+1)) v + t)
      (wageOn N x g main₀ + (t+(h main₀).1))
      (Price.weight (wageOn N x g) w + (t+(h main₀).1))
      (wageOn N x (g+1) main₀ + t) := by
  have u := r.calendar
  obtain ⟨y,z₁⟩ := Price.charge (d:=0) (hit:=False) u.data.saved u.data.odd
    u.calendar.labels.1.forgetful (toHead r w) ((Calendar.panel u.data u.active z u.calendar).sound u.safe)
    r.here (u.calendar.sound (Calendar.lower u.data u.calendar u.safe))
    u.calendar.labels.1.account (deck (boxes r.good)) (Ordered.split (unit d) b) b.prop r.active
    (marked u r.positive b mark) t (fun a => a.elim)
  have m := z₁.move (Nat.eq_zero_of_le_zero ((count u r.positive b).trans free.le))
  rw [(u.calendar.unique (Agenda.available r.here)).allEq y (toChild r b v)] at m
  have o := (u.enters r.positive b).1
  have a : wageOn N x g main₀ = p main₀ := u.slice.price r.positive.le r.sums r.own
  have l : wageOn N x (g+1) main₀ = Drain.before R p h main₀ :=
    u.outer.price r.positive r.sums r.own
  have j : wageOn N x (g+1) old₀ = Drain.before R p h old₀ :=
    u.outer.price o r.sums r.own
  rw [a,l,j,local_price u.slice (Calendar.panel u.data u.active z u.calendar)
    (parent r) rfl r.own r.sums r.positive.le w,
    local_price u.outer u.calendar (child r b) (inside u r.positive b) r.own r.sums o v]
  exact m

end Retire
end NR15.Flag.Ordered

