import NR15.Flag.HarborWhiteStage
import NR15.Flag.FoamArrival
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


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)


namespace Flood
open NR15.Flag.Aux TF Bundle
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₀ : Alt A} (h₀ : Tide x A τ f pay s Y a₀ E₀ 0) (v₀ : Level.Sound N x)
    {d₀ D₀ : Ledger F N (Fin m)} {X : Fin d₀.n → Fin N → F}
    {P₁ : Bundle.Packet} {b l : ℕ}

open Pale
variable {z₀ : Batch.Input F} {src : ℕ → Fin m}
    {I : Ids} (r : Profile M x τ f)
    (calendar : Begins x A τ f pay s Y 0)
    (grows : Growing N x 0)
    (plan : Layout r.sound a I)
    (filled : Filled M r.sound a I z₀ src)
local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub (Profile.sound r) a)

open NR15.Flag.Numerical
variable {M₀ : Mem ℕ} {n j₁ K₀ J₀ l₁ k₀ : ℕ}
    {G L : Grid F} {Φ : ℕ → Dual F (Fin N → F)}
    {σ : ℕ} {A₀ : TagTree.Array}
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ X)
    (old : Bundle.Resides d₀ P₁ Fin.val A₀ n k₀)
    (cell : AtCell x Y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (paint : Paint x s)
    (gap : Fold.top a < Fold.bot a)
    (keys : ∀ i : Fin N, M₀ i.val = Zone.physical K₀ i.val)
    (actual : Torch.Actual r.sound E₀ Φ)
    (leaves : ∀ i < m, TagTree.Valid A₀ n i {i} 2)
    (low : Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank r.sound a)) ≤ n)
    (high : n ≤ Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank r.sound a)) + K₀)
    (live : Crossing.support P₁ false ⊆ Zone.arms K₀ (Ridge.rank r.sound a))
local notation "rk₀" => (Ridge.rank (Profile.sound r) a)
local notation "pos₀" => (Zone.base K₀ σ rk₀)
local notation "pin₀" => (Zone.mark K₀ pos₀ + 1)
local notation "uid₀" => (fun i : Fin N => M₀ i.val)
local notation "test₀" => (Torch.code (Fin.val a) true)
local notation "read₀" => (L test₀)
local notation "page₀" => (Torch.paper M a I true)
local notation "ticket₀" => ((Slip.clear M,(Fin.val a),I) : Slip.Ticket F)
local notation "request₀" =>
  (((ticket₀,(P₁,pin₀),(fun _ _ => 0),n,A₀),M₀,G,read₀) : Brine.Request F)
local notation "batch₀" => (Slip.draft (Brine.job request₀))
local notation "left₀" => (den (Profile.sound r) a W d₀ X batch₀ t₀ n)
local notation "status₀" => (Chamber.content x E₀ s uid₀ left₀)
local notation "sent₀" => (Chamber.emits x E₀ s uid₀ (Profile.sound r) Φ a false L left₀)
local notation "scope₀" => (Fold.Body (Profile.sound r) a \ Fold.Core (Profile.sound r) a)
local notation "order₀" => ((request₀,page₀,t₀) : Brine.Order F)
local notation "event₀" => (Brine.entry order₀)

local notation "zone₀" => (fringeRows x (Profile.sound r) a s E₀ M₀)
local notation "receipt₀" => (Batch.run batch₀)
local notation "postpacket₀" => (Prod.fst (Prod.fst receipt₀))
local notation "posttag₀" => (Prod.snd (Prod.fst receipt₀))
local notation "bound₀" => (Batch.base batch₀ + Batch.width batch₀)
local notation "fees₀" => (Mix.Covers (Wedge.Form.val (matrixForm a₀)) zone₀ status₀ G)
variable {R₀ H₀ S₀ L₀ : ℕ} {δ : ℝ}
    (means : Chamber.Means δ r.sound K₀ R₀ H₀ S₀ L₀ J₀ l₁)
local notation "due₀" => (Chamber.due δ K₀ R₀ H₀ S₀ L₀ (Profile.sound r) a)
local notation "code₀" => (Torch.audience a true)
local notation "ask₀" => (((order₀,code₀,S₀*H₀,l₁),L) : Hearth.Bid F)

variable (bill : Batch.Shape d₀ D₀ z₀ src)
    (trail : Roll M x A τ f pay s Y (Fold.hub r.sound a) (Fold.bot a) d₀ (Fold.top a) D₀)
    (done : Under x (Fold.top a) (Fold.hub r.sound a) s D₀ (fore r.sound a W X bill))
    (post : Bundle.Resides D₀ (Batch.run z₀).1.1 Fin.val (Batch.run z₀).1.2
      (Batch.base z₀+Batch.width z₀) (k₀+4))

local notation "roof₀" => (roof (Profile.sound r) a W X bill (t₀+Torch.swing page₀))
local notation "stroke₀" => (paleStroke (Profile.sound r) a E₀ W t₀ event₀ z₀ M₀)
local notation "deck₀" => (Station.Menu.white (offer z₀ M₀ event₀))
local notation "right₀" => (Chamber.Stage s uid₀ E₀ Y τ f (Profile.sound r) a K₀ J₀ l₁
  left₀ roof₀ stroke₀ deck₀)
local notation "complete₀" => (Chamber.Done s uid₀ E₀ Y τ f (Profile.sound r) a K₀ J₀ l₁
  left₀ roof₀ stroke₀ deck₀ A₀ (k₀+4) Φ true (Hearth.endWhite ask₀))



include r calendar grows plan ws v old cell h₀ actual gap paint leaves keys low high live means
theorem chill (em : sent₀) (fees : fees₀)
    (side : ∀ i v, zone₀ false i v → Torch.Hears r.sound Φ a true L i v) :
    Hearth.spent δ ask₀ due₀ ∧
      ∃ (D₀ : Ledger F N (Fin m)) (src : ℕ → Fin m)
        (bill : Batch.Shape d₀ D₀ batch₀ src),
        Roll M x A τ f pay s Y hub₀ bot₀ d₀ top₀ D₀ ∧
        Filled M r.sound a I batch₀ src ∧
        Chamber.Done s uid₀ E₀ Y τ f r.sound a K₀ J₀ l₁ left₀
          (roof r.sound a W X bill (t₀+Torch.swing page₀))
          (paleStroke r.sound a E₀ W t₀ event₀ batch₀ M₀)
          (Station.Menu.white (offer batch₀ M₀ event₀))
          A₀ (k₀+4) Φ true (Hearth.endWhite ask₀) := by
  obtain ⟨D₁,f₁,y,w,h,f₀,k⟩ :=
    released h₀ r calendar grows plan ws v old cell paint actual leaves live em fees
  have g := packed h₀ r calendar grows plan f₀ ws v old cell paint gap keys actual
    low high live means y w h k rfl em side
  exact ⟨g.1,D₁,f₁,y,w,f₀,g.2⟩

end Flood
end NR15.Flag.Ordered
