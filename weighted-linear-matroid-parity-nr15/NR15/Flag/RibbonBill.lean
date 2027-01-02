import NR15.Flag.RibbonRetire
import NR15.Flag.RotorMeta
/-! A bound by all the labels in noncontinuing subtrees
is sufficient for a whole chain. -/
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


open NR15.Root.Flag

theorem lift {z : Lane.Meta F} {i n m : ℕ} {s t : Marks.Spot}
    (p : Lane.Visible z i s t n) (h : n ≤ m) : Lane.Visible z i s t m := by
  have q (g : Prop) (a : Marks.paid s t n g) : Marks.paid s t m g := by
    obtain ⟨e,z,w⟩ := a
    refine ⟨e,z,fun t => w.move ?_,fun t => w.touch ?_⟩ <;> omega
  refine ⟨?_,fun j g v => q g (p.price j g v),fun g v => q g (p.pivot g v)⟩
  intro L a g e
  have u := p.order L a g e
  exact ⟨u.keep,fun c b => u.cheap c (h.trans_lt b),fun c b => u.large c (h.trans_lt b)⟩

variable {X : Roster.Sheet F} {addr : Cells d → ℕ} {n : ℕ}
    [Nonempty (Wing d b)]
    (t : Core.View d b addr n X)
include r
theorem visible (a : t.Retirement all₀ f τ q)
    (mark : (some₀).Nonempty) (i : Wing d b) (a₁ : Mem F) (l : ℤ) :
    Lane.Visible (Core.View.settings z k b X a₁) (wireKey d b i)
      (point x l (d b) (TF.index d b i) v)
      (point x (l + (h (R.hub k)).1) t.result (t.position i) w)
      ((all₀).card - (some₀).card) := by
  rw [site r w t.result (t.position i) (l + (h (R.hub k)).1),link r b v (TF.index d b i) l]
  exact lift (a (marked r.calendar r.positive b mark)
    (toHead r w) (toChild r b v) i a₁ l) (count r.calendar r.positive b)

end Retire
end NR15.Flag.Ordered

