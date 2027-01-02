import NR15.Flag.PulsePoint
import NR15.Flag.RotorMake
import NR15.Flag.RotorPass
/-! A single heavy layer gives the unified retirement certificate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)


open NR15.Flag.Numerical
namespace Core.View
variable [Nonempty (Wing d u)] (b : View d u addr n V)
    {a₁ : Mem F} {j₀ : ℕ}

open Pulse Ordered.Retire
variable {B : Finset L}
    (w : Witness Y x τ f B g (R.hub k))
    (v : Witness Y x τ f B (g+1) (z.hubs.hub u.val))
    (t : ℤ)

def trigger (a : Rotor.Input F) (t : ℤ) : Event F :=
  ((a.2.1.1+t,a.2.1.2.2+t),Rotor.make a false,Rotor.make a true)

theorem trigger_at (a : Rotor.Input F) (t : ℤ) (e : Bool) :
    reel (trigger a t) e = Rotor.make a e := by cases e <;> rfl

local notation "head₀" => (R.hub k)
local notation "pre₀" => (z.hubs.hub (Subtype.val u))
local notation "fee₀" => (Prod.fst (h head₀))
local notation "job₀" => (Bundle.delivery V n fee₀)
local notation "src₀" => (portion x τ f B (g+1) pre₀)
local notation "dst₀" => (portion x τ f B g head₀)
local notation "costs₀" => (Drain.before R p h head₀,Drain.before R p h pre₀,p head₀ + fee₀)
include r c
theorem advances (a : b.Retirement dst₀ f τ q)
    (mark : (src₀).Nonempty) (a₁ : Mem F) (j₀ : ℕ) :
    Advances (trigger (job₀,costs₀,a₁,j₀) t) (beacon x t (d u) X v)
      (beacon x (t+fee₀) b.result (Bundle.issued job₀) w)
      ((dst₀).card - (src₀).card) := by
  refine ⟨?_,?_,?_⟩
  · change p head₀ + fee₀ + t = wageOn N x g head₀ + (t + fee₀)
    have l : wageOn N x g head₀ = p head₀ := r.calendar.slice.price r.positive.le r.sums r.own
    rw [l]
    omega
  · intro free
    have y := Retire.moves r u w v mark free t
    have l : wageOn N x (g+1) head₀ = Drain.before R p h head₀ :=
      r.calendar.outer.price r.positive r.sums r.own
    rw [l] at y
    exact y
  intro e j m
  rw [trigger_at] at m ⊢
  obtain ⟨l,h₁,h₂,h₃⟩ := b.flagged (black:=e) m
  change Lane.Visible (settings z k u V a₁) (Issue.keyOf (Roster.board V,e,n) j) _ _ _
  rw [h₃,beacon_arm c.prior (TF.index d u l) _ _ ((c.name l).trans h₂),
     beacon_arm (b.store_names c) (b.position l) _ _ ((b.retained h₁.1).trans h₂)]
  exact Retire.visible r u w v b a mark l a₁ t

end Core.View
end NR15.Flag.Aux

