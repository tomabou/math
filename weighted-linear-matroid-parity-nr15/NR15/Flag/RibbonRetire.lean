import NR15.Flag.RibbonPortion
/-! Normalize every local leg transition to public endpoints
and pay by the number of newly included real labels. -/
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

include r
theorem parent : Y g main₀ = parent₀ k := by
  rw [r.calendar.now,R.own]

theorem child : Y (g+1) old₀ = q b.val := by
  rw [r.calendar.next,z.hubs.own]

def toHead (r : Scene x A τ f pay Y g T z q k d)
    (w : Witness Y x τ f B g (R.hub k)) :
    Leg (Recover.restore z.split q z.boss P) R.hub k (portion x τ f B g (R.hub k)) :=
  localize w (parent r) rfl

def toChild (r : Scene x A τ f pay Y g T z q k d) (b : ChildrenAt z k)
    (v : Witness Y x τ f B (g+1) (z.hubs.hub b.val)) :
    Leg q z.hubs.hub b.val (partID (Drain.owners z.hubs τ f)
      (portion x τ f B g (R.hub k)) b.val) :=
  localize v (child r b) (inside r.calendar r.positive b)

theorem site (D : Ledger F N L) (l : Fin D.n) (t : ℤ) :
    point x t D l w = TF.spot (R:=R) p t D l (toHead r w) :=
  local_point r.calendar.slice
    (Calendar.panel r.calendar.data r.calendar.active z r.calendar.calendar)
    (parent r) rfl r.own r.sums r.positive.le w D l t

theorem link (l : Fin (d b).n) (t : ℤ) :
    point x t (d b) l v =
      TF.spot (R:=z.hubs) (Drain.before R p h) t (d b) l (toChild r b v) :=
  local_point r.calendar.outer r.calendar.calendar
    (child r b) (inside r.calendar r.positive b) r.own r.sums
    (r.calendar.enters r.positive b).1 v (d b) l t

include w in
theorem down (mark : (some₀).Nonempty) :
    Nonempty (Witness Y x τ f B (g+1) old₀) := by
  have u := r.calendar
  obtain ⟨y,_⟩ := Price.charge (d:=0) (hit:=False) u.data.saved u.data.odd
    u.calendar.labels.1.forgetful (toHead r w) ((Calendar.panel u.data u.active z u.calendar).sound u.safe)
    r.here (u.calendar.sound (Calendar.lower u.data u.calendar u.safe))
    u.calendar.labels.1.account (deck (boxes r.good)) (Ordered.split (unit d) b) b.prop r.active
    (marked u r.positive b mark) 0 (fun a => a.elim)
  exact ⟨publish y (child r b) (inside u r.positive b).symm⟩

end Retire
end NR15.Flag.Ordered

