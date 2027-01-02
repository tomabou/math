import NR15.Flag.PulseCert
import NR15.Flag.AuxRetire
/-! Both concrete compilers produce safe phases on physical inputs. -/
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

local notation "head₀" => (R.hub k)
local notation "pre₀" => (z.hubs.hub (Subtype.val u))
local notation "fee₀" => (Prod.fst (h head₀))
local notation "job₀" => (Bundle.delivery V n fee₀)
local notation "costs₀" => (Drain.before R p h head₀,Drain.before R p h pre₀,p head₀ + fee₀)

include r c
theorem safe (a₁ : Mem F) (j₀ : ℕ) (t : ℤ) :
    Face.Safe x Y τ f ⟨g+1,pre₀,d u,X,t⟩
      ⟨g,head₀,b.result,Bundle.issued job₀,t+fee₀⟩ (trigger (job₀,costs₀,a₁,j₀) t) := by
  refine ⟨fun B => Retire.sub r.calendar r.positive u,?_⟩
  rintro B m _ _ ⟨w,rfl⟩ ⟨v,rfl⟩
  exact advances r c b v w t (Core.retire r c b _) m a₁ j₀

end Core.View
end NR15.Flag.Aux

namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {m : ℕ} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {f : Fin m → K}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} 



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)


namespace Pale
open TF NR15.Flag.Aux


open Retire Pf.Tag.Setting
variable {B : Finset (Fin m)}
    {d₀ : Ledger F N (Fin m)}
    {i₀ : Fin N}


open NR15.Root.Flag NR15.Flag.Ribbon

open Pulse Bundle.Fringe


variable {Z : Bundle.Fringe.Input}
    (p₀ : ∀ B, Passage y x τ f B t i d₀ g i d)
    (rise : wageOn N x t i < wageOn N x g i)
    (a : Bundle.Stores d₀ (old Z)) (b : Bundle.Stores d (finish Z))
include p₀ rise a b
theorem safe (r : ℤ) (j₀ : ℕ) (X : Mem F) :
    Face.Safe x y τ f ⟨t,i,d₀,old Z,r⟩
      ⟨g,i,d,finish Z,r+(wageOn N x g i - wageOn N x t i)⟩
      (trigger (old Z,j₀,X,wageOn N x t i,cap x g t i) r) := by
  refine ⟨fun B => (p₀ B).sub,?_⟩
  rintro B m _ _ ⟨u,rfl⟩ ⟨w,rfl⟩
  exact (p₀ B).advances u w rise a b r j₀ X m

end Pale
end NR15.Flag.Ordered

