import NR15.Flag.VesselWhite
import NR15.Flag.VesselPrint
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
    (means : Chamber.Means δ p (Prod.fst code) R h S L J l)
    (keys₀ : ∀ i : Fin N, ξ i.val = Zone.physical (Prod.fst code) i.val)
    (cold : Coffer p (Prod.fst code) t₀ s ξ E V Ψ q₀ false W₀ D B L₀)
    (white₀ : Beat p q q₀ true n)
    (leaves : ∀ i < m, TagTree.Valid B W₀.limit i {i} 2)

local notation "slot₀" => (Ridge.address (Prod.fst code) p t₀ q₀)
local notation "reading₀" => (Torch.code (Fin.val q₀) true)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "fringe₀" => (Flood.fringeRows x p q₀ s E ξ)
local notation "here₀" => (Chamber.content x E s uid₀ W₀)
local notation "layout₀" => (Torch.pairs a q₀)
local notation "paper₀" => (Torch.paper a q₀ layout₀ true)
local notation "pale₀" => (Zone.mark (Prod.fst code) slot₀+1)
local notation "ticket₀" => ((Slip.clear a,(Fin.val q₀),layout₀) : Slip.Ticket F)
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
local notation "due₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)
local notation "fee₁" => (height p q₀ false + 4)
local notation "core₀" => (Fold.Core p q₀)
local notation "hub₀" => (Fold.hub p q₀)
local notation "bot₀" => (Fold.bot q₀)
local notation "top₀" => (Fold.top q₀)
local notation "phys₀" => (Chamber.Cell.physical W₀)
local notation "arm₀" => (Chamber.Cell.value W₀)
local notation "∂₀" => (Chamber.Cell.data W₀)

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)

local notation "ready₀" => ((H,B,L₀,shift₀,mark₀,package₀) : Status F)
local notation "proceed₀" => (((n,1,G),header₀,ready₀,w₀) : Task F)
local notation "response₀" => (white proceed₀ seal₀)

include r₀ cold walk cal inc dye real means keys₀ white₀ leaves stamp focus
theorem pale_print (C : Relay.Solver F)
    (fee : Mix.Covers (Wedge.Form.val (matrixForm alt)) fringe₀ here₀ G)
    (side : ∀ i v, fringe₀ false i v → Torch.Hears p Ψ q₀ true L₀ i v) :
    ∃ W₂ D₂ u₁, launch C δ proceed₀ u₁ due₀ ∧
    Printed C A r₀ pay s V ξ code t₀ pick E Ψ q₀ true W₀ W₂ D₂ B n J l D fringe₀ u₁ := by
  obtain ⟨f₁,d₁,e₁,bill,summer,full,done₁,coff,join,add⟩ :=
    pale_stage r₀ walk cal inc dye real means keys₀ cold white₀ leaves w₀.2 fee side
  let W₂ := Flood.roof p q₀ phys₀ arm₀ bill (shift₀ + Torch.swing paper₀)
  have h : PaleRecord r₀ q₀ A pay s V W₀ W₂ bid₀ :=
    ⟨layout₀,e₁,Torch.scheduled r₀,rfl,rfl,rfl,rfl,⟨bill⟩,summer,full,rfl,rfl,rfl,rfl,bill,rfl⟩
  have b₁ : (note response₀.2 n).2 = bid₀ :=
    (latest_white proceed₀ seal₀).trans (bid_eq r₀ stamp focus white₀)
  have seen : stored C A r₀ pay s V ξ code t₀ pick q₀ true W₀ W₂ B seal₀.1.2.1
      (note response₀.2 n) stroke₀ E := by
    unfold stored
    simp only [ite_true,b₁]
    refine ⟨h,?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | trivial
  refine ⟨W₂,stroke₀,response₀,?_,?_⟩
  · exact light r₀ stamp focus C white₀ means.budget le_rfl f₁
  exact printed (u:=response₀) r₀ white₀ done₁ coff seen cold.axis cold.level
    (fun h => Bool.noConfusion h) (fun _ => join) add

end NR15.Flag.Aux.Vessel



