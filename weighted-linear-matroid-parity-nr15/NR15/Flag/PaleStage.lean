import NR15.Flag.VesselPale
import NR15.Flag.VesselCoffer
import NR15.Flag.HarborIce
import NR15.Flag.VesselPost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open NR15.Root Ridge

open NR53.Wedge Shadow
variable {D₂ : Station.Stroke F N} {alt : Alt A}
    (walk : Tide x A job f pay s V alt E 0)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
    (real : Torch.Actual p E Ψ)
    (means : Chamber.Means δ p K R h S L J l)
    (keys₀ : ∀ i : Fin N, ξ i.val = Zone.physical K i.val)
    (cold : Coffer p K t₀ s ξ E V Ψ q₀ false W₀ D B L₀)
    (white₀ : Beat p q q₀ true n)
    (leaves : ∀ i < m, TagTree.Valid B W₀.limit i {i} 2)

local notation "slot₀" => (Ridge.address K p t₀ q₀)
local notation "reading₀" => (Torch.code (Fin.val q₀) true)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "fringe₀" => (Flood.fringeRows x p q₀ s E ξ)
local notation "here₀" => (Chamber.content x E s uid₀ W₀)
variable {I : Ids}
local notation "paper₀" => (Torch.paper a q₀ I true)
local notation "pale₀" => (Zone.mark K slot₀+1)
local notation "ticket₀" => ((Slip.clear a,(Fin.val q₀),I) : Slip.Ticket F)
local notation "package₀" => (Chamber.Cell.packet W₀)
local notation "mark₀" => (Chamber.Cell.limit W₀)
local notation "shift₀" => (Chamber.Cell.shift W₀)
local notation "ask₀" =>
  (((ticket₀,(package₀,pale₀),(fun _ _ => 0),mark₀,B),ξ,G,L₀ reading₀) : Brine.Request F)
local notation "order₀" => ((ask₀,paper₀,shift₀) : Brine.Order F)
local notation "bid₀" => (((order₀,Torch.audience q₀ true,S*h,l),L₀) : Hearth.Bid F)
local notation "batch₀" => (Slip.draft (Brine.job ask₀))
local notation "entry₀" => (Brine.entry order₀)
local notation "stroke₀" =>
  (Flood.paleStroke p q₀ E (Chamber.Cell.physical W₀) shift₀ entry₀ batch₀ ξ)
local notation "page₀" => (Station.Menu.white (Flood.offer batch₀ ξ entry₀))
local notation "seal₀" => (Hearth.endWhite bid₀)
local notation "due₀" => (Chamber.due δ K R h S L p q₀)
local notation "fee₁" => (height p q₀ false + 4)
local notation "core₀" => (Fold.Core p q₀)
local notation "hub₀" => (Fold.hub p q₀)
local notation "bot₀" => (Fold.bot q₀)
local notation "top₀" => (Fold.top q₀)
local notation "phys₀" => (Chamber.Cell.physical W₀)
local notation "arm₀" => (Chamber.Cell.value W₀)
local notation "∂₀" => (Chamber.Cell.data W₀)

include cold
theorem remain_I : W₀ = Flood.den p q₀ phys₀ ∂₀ arm₀ batch₀ shift₀ mark₀ := by
  change W₀ = ⟨bot₀,hub₀,phys₀,∂₀,arm₀,package₀,shift₀,mark₀⟩
  have h : W₀.level = bot₀ := cold.level
  rw [← cold.axis,←h]

include means in
theorem next_I (z : Cassette.History F)
    (done₀ : Chamber.Done s uid₀ E V job f p q₀ K J l W₀ W₁
      stroke₀ page₀ B fee₁ Ψ true seal₀)
    (top : W₁.level = top₀) (axis : W₁.pivot = hub₀)
    (size : W₁.limit ≤ W₀.limit + W₁.data.n) :
    Coffer p K t₀ s ξ E V Ψ q₀ true W₁ stroke₀ seal₀.1.2.1 seal₀.2 ∧
      Station.Joined (Chamber.node x E W₀) D stroke₀ ∧
      Foam.Adds s ξ (Chamber.node x E W₀).chart.dom stroke₀ fringe₀ := by
  refine ⟨incoming (u:=(seal₀,z)) done₀ means.dims cold.names cold.lower ?_
    (raised _ _).le size axis top rfl rfl,?_,?_⟩
  · rw [Bool.toNat_true,one_mul]; exact cold.upper rfl
  · refine ⟨?_,fun _ _ g => g.elim⟩
    change Station.named D < pale₀
    rw [show Station.named D = Zone.mark K slot₀ from cold.mark]
    exact Nat.lt_succ_self _
  change Foam.Adds _ _ (Level.cell x W₀.level W₀.pivot) _ _
  rw [cold.axis,show W₀.level = bot₀ from cold.level]
  exact Foam.pale_arrival _



include r₀ walk cal inc dye real means keys₀ white₀
theorem warm_stage (z : Cassette.History F)
    (side : ∀ i v, fringe₀ false i v → Torch.Hears p Ψ q₀ true L₀ i v)
    {d₁ : Ledger F N (Fin m)} {src : ℕ → Fin m}
    (plan : Layout p q₀ I) (bill : Batch.Shape ∂₀ d₁ batch₀ src)
    (trail : Roll a x A job f pay s V hub₀ bot₀ ∂₀ top₀ d₁)
    (full : Filled a p q₀ I batch₀ src)
    (post : Bundle.Resides d₁ (Batch.run batch₀).1.1 Fin.val (Batch.run batch₀).1.2
      (Batch.base batch₀+Batch.width batch₀) fee₁) :
    let W₂ := Flood.roof p q₀ phys₀ arm₀ bill (shift₀ + Torch.swing paper₀)
    Hearth.spent δ bid₀ due₀ ∧
    Chamber.Done s uid₀ E V job f p q₀ K J l
      W₀ W₂ stroke₀ page₀ B fee₁ Ψ true seal₀ ∧
    Coffer p K t₀ s ξ E V Ψ q₀ true W₂ stroke₀ seal₀.1.2.1 seal₀.2 ∧
      Station.Joined (Chamber.node x E W₀) D stroke₀ ∧
      Foam.Adds s ξ (Chamber.node x E W₀).chart.dom stroke₀ fringe₀ := by
  have w := cold.ready
  have y := w.inside
  have v := w.physical
  have l₁ := w.under
  rw [cold.axis,show W₀.level = bot₀ from cold.level] at y v l₁
  have eq := remain_I (a:=a) (G:=G) (I:=I) cold
  have em := cold.emitted
  rw [eq] at em
  have under := Flood.remains r₀.sound.own r₀.sums walk.walk v l₁ y bill full.base full.finish
    (trail.check y)
  obtain ⟨c,d₁'⟩ := Flood.packed (G:=G) walk r₀ cal inc plan full v l₁ cold.evidence y dye
    (white₀.openAt rfl) keys₀ real cold.lower (cold.upper rfl) cold.active means
    bill trail under post rfl em side
  unfold Ridge.address at eq
  rw [← eq] at d₁'
  have h : d₁.n = Batch.width batch₀+∂₀.n := Bundle.Fringe.Shape.size bill
  refine ⟨c,d₁',next_I means cold z d₁' rfl rfl ?_⟩
  change mark₀+Batch.width batch₀ ≤ mark₀+d₁.n
  omega

end NR15.Flag.Aux.Vessel
