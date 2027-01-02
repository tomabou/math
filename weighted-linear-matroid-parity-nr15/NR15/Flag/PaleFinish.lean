import NR15.Flag.WarmRepeated
import NR15.Flag.VesselWhiteStep
import NR15.Flag.PaleAgain
import NR15.Flag.PaleFile
import NR15.Flag.PaleWarm
import NR15.Flag.PaleFore
import NR15.Flag.WarmResponse
import NR15.Flag.PaleRelayed
import NR15.Flag.PaleReplayed
import NR15.Flag.VesselHeavyStep
import NR15.Flag.WarmRelayed
import NR15.Flag.WarmCompanion
import NR15.Flag.WarmFile
import NR15.Flag.WarmAccept
import NR15.Flag.WarmPrint
import NR15.Flag.VesselRestored
import NR15.Flag.VesselPosition
import NR15.Flag.WarmSupplied
import NR15.Flag.WarmMirror
import NR15.Flag.WarmPins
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
open Ridge NR53.Skew.Hubs NR53.Wedge

variable {w : Cassette.History F} {Z₁ : TagTree.Array}
    {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {Y : Station.Node F N}

variable {X₀ : Mem (Chamber.Cell F N m)}
    {r₁' : Profile a x job f}
    {w₁ : Cassette.History F}
    {tag : TagTree.Array}

variable {B' : Mem (Mix.Reg F N)} {shelf : Ramp.Rack.ListAt}

variable {cut : ℕ} {seed : Chamber.Cell F N m}
    {L₂ : Grid F}

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    
variable {M m₂ : ℕ} {x₂ : Cabinet F} {U₂ : Type} {a₂ : Fold.Panel F}
    {job₂ : Reprice.Task U₂ M} {f₂ : Fin m₂ → U₂} {pay₂ : Fin m₂ → ℤ}
    {q₂ : Fold.Slot x₂} {code₂ : Epoch.Codes}
    {t₂ : Fold.Slot x₂ → ℕ} {pick₂ : Fold.Slot x₂ → Fin M}
    {A₂ : Matrix (Fin M) (Fin M) F} {V₂ : Publication F M (Fin m₂)}
    {s₂ : Fin M → ℤ} {E₂ : Pullback F M} {ξ₂ : Mem ℕ} {alt₂ : Alt A₂}
    {p₂ : Level.Sound M x₂} {P₂ Q₂ : Mix.Reg F M}
    {Y₂ : Fin M → Fin M → F} {z₂ : Mem Card}
    {Ψ₂ : ℕ → Dual F (Fin M → F)}
    {W₂ W₃ W₄ : Chamber.Cell F M m₂} {page₂ page₃ : Note F}
    {T₂ : Mem (Station.Node F M)} {D₂ : Mem (Station.Stroke F M)}
    {B₂ Z₂ : TagTree.Array}
    {r₂ : Profile a₂ x₂ job₂ f₂}
    {α : Fin M → Fin N} {L₁ : Log} {hits : Set (Fin M)}
    {π : (Fin M → F) →ₗ[F] (Fin N → F)}
    {alt : Alt A} (walk : Tide x A job f pay s V alt E 0)
    (walk₂ : Tide x₂ A₂ job₂ f₂ pay₂ s₂ V₂ alt₂ E₂ 0)
    (dye : Paint x s) (dye₂ : Paint x₂ s₂)


variable (env : Companion p₂ p L₁ hits α π q₂ q₀ t₂ t₀ pick₂ pick E₂ E s₂ s
    a₂ a code₂ code Q₂ Q z₂ z₀)
local notation "old₀" => (Sail.heading code₂ p₂ t₂ pick₂ q₂)
local notation "now₀" => (Sail.heading code p t₀ pick q₀)
open Bottom
variable (past : File C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₂ true n T₂ D₂ P₂ z₂
    B B₂ Z₂ page₂ W₂ W₃ W₄)
    (match₀ : Coupled x₂ x E₂ E α π W₂ (X₀ n))


variable (cal : Begins x A job f pay s V 0)
    (cal₂ : Begins x₂ A₂ job₂ f₂ pay₂ s₂ V₂ 0)
    (inc : Growing N x 0) (white₀ : Beat p q q₀ true n)
    (real : Torch.Actual p E Ψ)
    (means : Chamber.Means δ p code.1 R h S L J l)
    (keys₀ : ∀ i : Fin N, ξ i.val = Zone.physical code.1 i.val)
    (cold : Coffer p code.1 t₀ s ξ E V Ψ q₀ false W₀ D B L₀)
    (leaves : ∀ i < m, TagTree.Valid B W₀.limit i {i} 2)
    (coupling : Coupled x₂ x E₂ E α π W₃ W₀)
    (lim : W₀.limit = W₃.limit)
    {I : Ids} {X : Brine.Request F}
    (ticket : X.1.1 = (Slip.clear a,q₀.val,Mix.applyIds L₁.1 I))
    (packet₁ : X.1.2.1.1 = W₀.packet)
    (choose₁ : X.1.2.1.2 = Wharf.pin (Sail.heading code p t₀ pick q₀) + 1)
    (low₁ : X.1.2.2.2.1 = W₀.limit) (tree₁ : X.1.2.2.2.2 = B) (uid₁ : X.2.1 = ξ)
    (table₁ : X.2.2.1 = Brine.recover (Brine.pass page₂.2.1.1.1,ξ,L₁.1))
    (prior₁ : page₂.2.1.1.1.1.1 = (Slip.clear a₂,q₂.val,I))

local notation "ask₂" => (Prod.fst (Prod.fst (Prod.fst (Prod.snd page₂))))
local notation "Y₀₀" => (Slip.draft (Brine.job X))
local notation "Y₂₂" => (Slip.draft (Brine.job ask₂))
local notation "I₁" => (Mix.applyIds (Prod.fst L₁) I)
local notation "hub₀" => (Fold.hub p q₀)
local notation "hub₂" => (Fold.hub p₂ q₂)
local notation "port₀" => (Chamber.Cell.data W₀)
local notation "port₂" => (Chamber.Cell.data W₃)
local notation "right₂" => (Chamber.Cell.data W₄)

local notation "synthetic₀" => (Brine.recover (Brine.pass ask₂,ξ,Prod.fst L₁))
local notation "slot₀" => (Ridge.address (Prod.fst code) p t₀ q₀)
local notation "reading₀" => (Torch.code (Fin.val q₀) true)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "fringe₀" => (Flood.fringeRows x p q₀ s E ξ)
local notation "here₀" => (Chamber.content x E s uid₀ W₀)
local notation "paper₀" => (Torch.paper a q₀ I₁ true)
local notation "pale₀" => (Zone.mark (Prod.fst code) slot₀+1)
local notation "ticket₀" => ((Slip.clear a,(Fin.val q₀),I₁) : Slip.Ticket F)
local notation "package₀" => (Chamber.Cell.packet W₀)
local notation "mark₀" => (Chamber.Cell.limit W₀)
local notation "shift₀" => (Chamber.Cell.shift W₀)
local notation "ask₀" =>
  (((ticket₀,(package₀,pale₀),(fun _ _ => 0),mark₀,B),ξ,synthetic₀,L₀ reading₀) : Brine.Request F)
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
local notation "response₀" => (Warm.accepted proceed₀ bid₀ seal₀)


local notation "request₀" => ((proceed₀,page₂) : Warm.Feed F)
local notation "fresh₀" => (Warm.coupon request₀ (Prod.fst L₁))

open NR53.Branched.Rescan.Period
variable (broad : Bound.Broad N x)
    (broad₂ : Bound.Broad M x₂)
    (side : ∀ i v, Flood.fringeRows x p q₀ s E ξ false i v → Torch.Hears p Ψ q₀ true L₀ i v)

variable (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    {clock₀ : ℕ} (age : Clock p t₀ clock₀)
    (high : m ≤ code.1) (leaf : Identifies a Z m) (size : m ≤ cut)
    (limit : (X₀ n).limit = W₂.limit)
    (regular : W₂.limit = W₃.limit)
local notation "state₁" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₁" => (((n,1,G),state₁) : Task F)

section

include r₂ r₁' stamp focus white₀ means prior₁ env coupling
theorem glowing
    (pk : W₃.packet = (Batch.handle Y₂₂).1)
    (spent : Hearth.spent δ bid₀ due₀) :
    Warm.quote δ L₁.1 request₀ response₀ due₀ := by
  have layout : I₁ = Mix.applyIds L₁.1 (ask₂).1.1.2.2 := by
    change _ = Mix.applyIds L₁.1 page₂.2.1.1.1.1.1.2.2
    rw [prior₁]
  have e : Warm.restore fresh₀ = bid₀ :=
    bid_restored r₁' stamp focus white₀ layout rfl
  have p : (bid₀).1.1.1.1.2.1.1 = (ask₂).1.2.1.1 := coupling.packet.trans pk
  have z : Warm.affordable fresh₀ due₀ := Ivory.affordable (u:=bid₀) (v:=bid proceed₀)
    r₂ r₁' env.growth env.aligned env.step prior₁ rfl rfl p spent
  refine ⟨due₀,means.budget,le_rfl,z,?_,?_⟩
  · rw [e];exact spent
  rw [Warm.acceptedAt]
  change Warm.accepted proceed₀ (Warm.restore fresh₀) (Hearth.endWhite (Warm.restore fresh₀)) = _
  rw [e]

end

section

include r₁' stamp focus walk walk₂ env past cal cal₂ inc dye white₀ real means keys₀ cold
include leaves coupling lim broad broad₂ side prior₁
set_option maxHeartbeats 700000 in
theorem repeat_ready {src : ℕ → Fin m₂}
    (oldLayout : Layout p₂ q₂ I)
    (pk : W₃.packet = (Batch.handle Y₂₂).1)
    (pq : W₄.packet = (Batch.run Y₂₂).1.1)
    (pt : W₃.limit = Batch.base Y₂₂)
    (ps : W₄.limit = Batch.base Y₂₂ + Batch.width Y₂₂)
    (shape : Batch.Shape port₂ right₂ Y₂₂ src)
    (flow : Roll a₂ x₂ A₂ job₂ f₂ pay₂ s₂ V₂ hub₂ (Fold.bot q₂) port₂ (Fold.top q₂) right₂)
    (fill : Filled a₂ p₂ q₂ I Y₂₂ src)
    (roof : W₄ = Flood.roof p₂ q₂ W₃.physical W₃.value shape W₄.shift) :
    ∃ W₁ D₁ u,
      Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ true W₀ W₁ D₁ B n J l D fringe₀ u ∧
      Warm.quote δ L₁.1 request₀ u due₀ ∧ u.1.1.2.1 = B ∧ Untouched proceed₀ u ∧
      Relayed x₂ x E₂ E α π W₄ W₁ ∧ ∀ i < n, note u.2 i = note w₀.2 i := by
  obtain ⟨dup,stays,d₁,src',trail,copied,bill,fresh,post⟩ :=
    Companion.reissue (r₁':=r₁') (X:=ask₀) dye env past cal cal₂ inc means keys₀ cold leaves
      coupling lim rfl rfl rfl rfl rfl rfl rfl prior₁ oldLayout pk pq pt ps shape flow fill
  have plan := env.step.ordered_map p₂ p env.growth env.aligned oldLayout
  obtain ⟨fee,piece⟩ := warmed_white (G₀:=G) (G:=synthetic₀) (z₀:=z₀) (H:=H) (w₀:=w₀)
    r₁' stamp focus walk cal inc dye real means keys₀ cold white₀ C side plan bill trail fresh post
  have price : Warm.quote δ L₁.1 request₀ response₀ due₀ :=
    glowing (r₂:=r₂) (r₁':=r₁') stamp focus env white₀ means coupling prior₁ pk fee
  have rr : Relayed x₂ x E₂ E α π W₄
      (Flood.roof p q₀ phys₀ arm₀ bill (shift₀ + Torch.swing paper₀)) :=
    Companion.relayed walk walk₂ env past inc cold coupling broad broad₂ r₁' shape flow roof
      bill copied dup _
  exact ⟨_,_,response₀,piece,price,stays,pale_silent white₀,rr,
    fun i h => Warm.prior proceed₀ bid₀ seal₀ h⟩

end

include v stamp focus walk walk₂ env past match₀ cal cal₂ inc dye white₀ real means
include broad broad₂ ρ age high leaf size limit regular
set_option maxHeartbeats 500000 in
theorem repeat_pale (index : B' n = fringe₀) :
    Repeated δ R h S L C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l n header₀ D₀ X₀ B x₂ E₂ α π W₄ (D₂ n) (Warm.replicas δ L₁.1) (run₁,page₂) := by
  obtain ⟨c,e⟩ := pale_status v white₀
  have legal : m ≤ (X₀ n).limit := by
    refine high.trans (le_trans ?_ c.lower)
    exact Nat.le_add_left _ _
  have valid : ∀ i < m, TagTree.Valid B (X₀ n).limit i {i} 2 :=
    fun i h => TagTree.Valid.leaf ((v.former i (h.trans_le size)).trans (leaf i h))
      (h.trans_le legal)
  have heard := v.trial n le_rfl _ _ white₀
  rw [index] at heard
  obtain ⟨I,src,plan,ticket,_,_,_,_,trail,fill,pk,pq,pt,ps,bill,roof⟩ := (past.white (p₂:=p₂)).1
  obtain ⟨W₁,D₁,u,written,price,stays,quiet,rr,notes⟩ :=
    repeat_ready (G:=G) (H:=H) (w₀:=w₀) (r₁':=r₁') stamp focus walk walk₂ dye env past
      cal cal₂ inc white₀ real means ρ.key c valid (past.pale_input match₀) (limit.trans regular)
      ticket broad broad₂ heard plan pk pq pt ps bill trail fill roof
  have piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ true (X₀ n) W₁ D₁ B
      n J l (D₀ (n-1)) (B' n) u := by rw [index];exact written
  obtain ⟨coupled,lim,echo⟩ := Companion.white_echo walk walk₂ env past match₀ piece rr
  refine repeat_step (page₂:=page₂) (G:=G) white₀ v piece rfl le_rfl ρ means notes
    e dye age stays (fun h => Bool.noConfusion h) quiet coupled lim echo ?_
  intro t b s
  obtain ⟨y,m,l,q,p,z⟩ := price
  exact ⟨_,⟨y,m,l.trans b,q,p,z⟩,s,rfl⟩

end NR15.Flag.Aux.Vessel


