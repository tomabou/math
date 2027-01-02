import NR15.Flag.RibbonRoll
import NR15.Flag.RibbonBill

/-! A normalized interval certificate for inherited positions. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)


namespace Pale
open TF NR15.Flag.Aux


open Retire Pf.Tag.Setting
variable {B : Finset (Fin m)}
    {d₀ : Ledger F N (Fin m)}
    {i₀ : Fin N}

structure Passage (y : Publication F N (Fin m)) (x : Cabinet F)
    (τ : Reprice.Task K N) (f : Fin m → K) (B : Finset (Fin m))
    (t : ℕ) (i₀ : Fin N) (d₀ : Ledger F N (Fin m))
    (g : ℕ) (i : Fin N) (d : Ledger F N (Fin m)) : Prop where
  size : d₀.n ≤ d.n
  sub : portion x τ f B t i₀ ⊆ portion x τ f B g i
  rate : ∀ u : Fin d₀.n, ∀ v : Fin d.n, v.val = d.n - d₀.n + u.val →
    d₀.price u + wageOn N x t i₀ = d.price v + wageOn N x g i
  child : (portion x τ f B t i₀).Nonempty →
    Witness y x τ f B g i → Nonempty (Witness y x τ f B t i₀)
  rank : (portion x τ f B t i₀).Nonempty →
    ∀ w : Witness y x τ f B g i, ∀ v : Witness y x τ f B t i₀,
    ∀ a : Fin d₀.n, ∀ b : Fin d.n, b.val = d.n - d₀.n + a.val →
    Leg.earlier (d₀.prior a) v → Leg.earlier (d.prior b) w
  cost : (portion x τ f B t i₀).Nonempty →
    (portion x τ f B t i₀).card = (portion x τ f B g i).card →
    ∀ w : Witness y x τ f B g i, ∀ v : Witness y x τ f B t i₀,
    Price.weight (wageOn N x t) v + wageOn N x t i₀ =
    Price.weight (wageOn N x g) w + wageOn N x g i

variable [Fintype U] {e : ChildrenAt z k → Ledger F N (Fin m)}
    {π : ChildrenAt z k → ℕ} {n : ℕ} {b : ChildrenAt z k}
    (a : Scene x A τ f pay y g T z q k e)
    (v : Ivory.Sane e b π n)
    (w : Agenda e b π n)
    (sized : (e b).n ≤ n)
    (order : ∀ j, (w.main j).val = n - (e b).n + j.val)

local notation "main₀" => (R.hub k)
local notation "old₀" => (z.hubs.hub (Subtype.val b))
local notation "all₀" => (portion x τ f B g main₀)
local notation "some₀" => (portion x τ f B (g+1) old₀)

include a v sized order in
theorem Passage.next :
    Passage y x τ f B (g+1) old₀ (e b) g main₀ w.result := by
  have c := a.calendar
  have o := c.enters a.positive b
  have m (u : Fin (e b).n) (t : Fin w.result.n)
      (p : t.val = w.result.n - (e b).n + u.val) : t = w.main u :=
    Fin.ext (p.trans (order u).symm)
  have r : wageOn N x g main₀ = p main₀ := c.slice.price a.positive.le a.sums a.own
  have l : wageOn N x (g+1) old₀ = p main₀ - (h main₀).1 := by
    rw [wageOn,c.outer.price o.1 a.sums a.own,v.main,upper_price]
  refine ⟨sized,Retire.sub c a.positive b,?_,fun mark u => down a b u mark,?_,?_⟩
  · intro u t d
    rw [m u t d,(w.old_result c.data c.active c.calendar c.safe a.here a.good v.main u).2.2.2,
      shift,r,l]
    omega
  · intro mark u y₀ i j d
    rw [m i j d]
    exact w.advance c.data c.active c.calendar c.safe a.here a.good v.main v.plain a.binary
      (Shift.side_unique v.tiny) v.inj v.low v.size (Retire.marked c a.positive b mark)
      (toHead a u) (toChild a b y₀) i
  intro mark paid u y₀
  have b₀ := Agenda.stable c.data c.active c.calendar c.safe a.here a.good v.main
    (Retire.marked c a.positive b mark) a.active (toHead a u) (toChild a b y₀)
    (Nat.eq_zero_of_le_zero (by simpa [paid] using Retire.count (B:=B) c a.positive b))
  rw [r,l,local_price c.slice (Calendar.panel c.data c.active z c.calendar)
    (parent a) rfl a.own a.sums a.positive.le u,
    local_price c.outer c.calendar (Retire.child a b) (inside c a.positive b) a.own a.sums o.1 y₀]
  unfold toHead toChild at b₀
  omega

end Pale
end NR15.Flag.Ordered

