import NR15.Flag.HearthDone
import NR15.Flag.HearthRate
import NR15.Flag.HearthWhite
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k t K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

variable {a b : Cell F N m} {c d : Bool} {G : Grid F}
    {i : Fin N} {j : ℕ} {v : Fin N → F}
    {Ψ : ℕ → Dual F (Fin N → F)}

open Station.Menu
variable {l : ℕ} {e : Station.Stroke F N} {P : Page F} {W : Torch.Page F}
  {ξ : Mem ℕ} {T : Finset (Fin N)}
local notation "here₀" => (node x E a)
local notation "next₀" => (node x E b)
local notation "ids₀" => (Mix.applyIds ξ (Torch.seats W))
local notation "tests₀" => (Torch.audience q d)
local notation "arms₀" => (Zone.arms K (Ridge.rank p q))

variable {N₀ R : ℕ}
local notation "cap₀" => (S*h)
local notation "width₀" => (S*Ridge.rows p q false)
local notation "rate₀" => (Replay.instant δ cap₀ L width₀)
local notation "job₀" => (atStage e P b W ξ q d cap₀ l)



variable {Z Z₁ : TagTree.Array} {u : Hearth.Seal F}
open Hearth
local notation "due₀" => (due δ K R h S L p q)

variable (z : Means δ p K R h S L J l)
    (g : Stage s uid E Y τ f p q K J l a b e P)
    (y : Seats p q b W)
    (ka : ∀ i : Fin N, ξ i.val = uid i)
    (inj : Function.Injective uid)
    (outside : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (walk : Tide x A τ f pay s Y alt E 0)
    (paint : Paint x s)
include z g y ka inj outside walk paint
local notation "output₀" => (issued e P b Z₁)
local notation "seal₀" => (trace x q d e P b Z₁ W ξ G cap₀ l)

theorem Stage.submit
    {J₀ : Relay.Solver F} {a₀ : Hearth.Job F} {out : Copper.Yield F} {r₀ : ℝ}
    (cards : Copper.Built J₀ (Hearth.order a₀) out r₀)
    (budget : r₀ ≤ due₀)
    (ready : Hearth.close a₀ out = output₀)
    (page : a₀.1.2.1 = W) (wire : a₀.2.1 = ξ) :
    Hearth.submitted J₀ δ ((a₀,tests₀,cap₀,l),G) seal₀ due₀ := by
  subst W ξ
  exact ⟨output₀,r₀,rate₀,⟨out,_,cards,le_rfl,ready.symm⟩,budget,z.one q,z.gross,
    g.ok y ka inj outside walk z.toPrice paint z.power,rfl⟩

theorem Stage.spend
    {a₀ : Brine.Order F}
    (budget : (Brine.cost a₀:ℝ) ≤ due₀)
    (ready : Hearth.paleClose a₀ = output₀)
    (page : a₀.2.1 = W) (wire : a₀.1.2.1 = ξ) :
    let w : Hearth.Bid F := ((a₀,tests₀,cap₀,l),G)
    Hearth.spent δ w due₀ ∧ Hearth.endWhite w = seal₀ := by
  subst W ξ
  have e : Hearth.applyWhite ((a₀,tests₀,cap₀,l),G) =
      ((a₀.2.1,a₀.1.2.1,tests₀,cap₀,l),G,output₀) := by rw [Hearth.applyWhite];exact congrArg _ (congrArg (Prod.mk G) ready)
  refine ⟨⟨budget,rate₀,z.one q,z.gross,?_⟩,?_⟩
  · rw [e]
    exact g.ok y ka inj outside walk z.toPrice paint z.power
  rw [Hearth.endWhite,e]
  rfl

end NR15.Flag.Aux.Chamber
