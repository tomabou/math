import NR15.Flag.WarmDirect
import NR15.Flag.WarmRigid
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
  {x : Cabinet F} {g : ℕ}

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

    {addr' : Cells d' → ℕ}
    {tag' : L' → ℕ}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))
    (ren : ∀ i, addr' (reindex same i) = addr i)


namespace Core
variable [Nonempty (Wing d u)] (b : View d u addr n V)


open Shadow.Screen

variable [Nonempty (Wing d' (I u))]
    (b' : View d' (I u) addr' n V) (v : Rigid z k z' k' σ I)
    {W : Fin N → Fin N → F} {W' : Fin M → Fin M → F}
    {X₀ : ∀ j, Fin (d j).n → Fin N → F}
    {X₁ : ∀ j, Fin (d' j).n → Fin M → F}
    (rows : ∀ i ∈ grove R k, W' (σ i) = send F σ (W i))
    (arms : ∀ l (i : Fin (d l).n) (j : Fin (d' (I l)).n), i.val = j.val → X₁ (I l) j = send F σ (X₀ l i))
    (ws : ∀ j : ChildrenAt z k, Physical x s (g+1) (childAt z k j) W)
    (hs : ∀ j, Under x (g+1) (childAt z k j) s (d j) (X₀ j))
local notation "source₀" => (Flood.inputs d W X₀)
local notation "source₁" => (Flood.inputs d' W' X₁)

include v rows arms r same

theorem renumbered (i : Cells d) :
    source₁ (reindex same i) = send F σ (source₀ i) := by
  rcases i with ⟨l,_|i⟩
  · change W' (childAt z' k' (I l)) = send F σ (W (childAt z k l))
    rw [v.heads]
    apply rows
    change R.ofAxis (z.hubs.hub l.val) = k
    rw [← z.belongs,z.hubs.own]
    exact l.prop
  exact arms l i (finCongr (same l).width i) rfl

include c b b' ren ws hs
theorem raised (i : Fin b.result.n) (i' : Fin b'.result.n)
    (h : i.val = i'.val) :
    grow source₁ (W' (R'.hub k')) b'.rev i' =
      send F σ (grow source₀ (W (R.hub k)) b.rev i) := by
  have e := renumbered r same v rows arms
  have m := View.actual_transport c same ren b b' e i i' h
  have w : b'.witness.price i' = b.witness.price i :=
    (b'.price _).trans ((congrArg _ h.symm).trans (b.price _).symm)
  change Shadow.amend z' k' (W' (R'.hub k')) (b'.witness.price i')
    (Shadow.Screen.direct source₁ b'.rev i') =
      send F σ (Shadow.amend z k (W (R.hub k)) (b.witness.price i)
        (Shadow.Screen.direct source₀ b.rev i))
  rw [v.pair.pin,rows _ (R.own k),m,w]
  exact v.amend_at (Shadow.Screen.direct_zone (v:=b.rev) (Flood.ready r ws hs) i)
    (Flood.pivot r ws).here _

end Core
end NR15.Flag.Aux
