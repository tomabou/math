import NR15.Flag.VesselPrint
import NR15.Flag.WarmEcho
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
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "ship₀" => (Sail.sailing a H aim₀ q₀)
local notation "layout₀" => (Torch.pairs a q₀)

local notation "left₀" => (Torch.paper a q₀ layout₀ false)
local notation "right₀" => (Torch.paper a q₀ layout₀ true)
local notation "row₀" => (L₀ (Torch.code (Fin.val q₀) false))
local notation "row₁" => (L₀ (Torch.code (Fin.val q₀) true))
local notation "job₀" => (((ship₀,left₀,G,row₀,B),ξ,Δ) : Hearth.Job F)
local notation "req₀" =>
  (((job₀,Torch.audience q₀ false,S*h,l),L₀) : Hearth.Demand F)

variable {W₂ : Chamber.Cell F N m} {D₂ : Station.Stroke F N}
    {result : Hearth.Seal F} {out : Copper.Reply F}
    (heavy : Beat p q q₀ false n)
    (means : Chamber.Means δ p code.1 R h S L J l)
local notation "response₀" => (black pack₀ (result,out))
local notation "due₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)


open Bottom
variable {alt : Alt A}
    (walk : Tide x A job f pay s V alt E 0)
    (dye : Paint x s)
    (witness : Black r₀ q₀ A pay s V C (Sail.heading code p t₀ pick q₀) B H W₀ W₁ out E D)
local notation "bot₀" => (Fold.bot q₀)
local notation "pre₀" => (Chamber.Cell.pivot W₀)
local notation "hub₀" => (Fold.hub (Profile.sound r₀) q₀)
local notation "now₀" => (wageOn N x (bot₀+1))
local notation "top₀" => (wageOn N x bot₀ hub₀)
local notation "change₀" => (top₀-now₀ hub₀)
local notation "charge₀" => (now₀ hub₀,now₀ pre₀,Pale.cap x bot₀ (bot₀+1) hub₀)
local notation "stamp₀" => (Wharf.beginAt aim₀)
local notation "exec₀" =>
  (Bundle.delivery (Prod.fst (Prod.fst out)) stamp₀ (Int.toNat change₀))
local notation "mark₀" => (Wharf.pin aim₀)
local notation "fee₀" => (Prod.snd (Prod.fst out))

include r₀ walk dye witness
theorem black_token (V₀ : Mem F) :
    Torch.swing left₀ = change₀ ∧
    (Copper.entry (Hearth.order (((ship₀,left₀,G,V₀,B),ξ,Δ)),out)).1 =
      Core.View.trigger (exec₀,charge₀,fee₀,mark₀) Δ := by
  obtain ⟨U,H',u,D',R',p',h',P',T',z',q₁,k,b,d,ne,θ,v,c,best,mounted,
    layout,hit,_,_,_,_,_,_,W,X,_,_,start,_⟩ := witness
  have e : W₀.pivot = tip b := congrArg Chamber.Cell.pivot start
  have scene := Bottom.scene r₀ dye c mounted
  have ready := Bottom.prepared (I:=layout₀) (V:=V₀) (G:=G)
    r₀ dye c mounted layout le_rfl
  have g := Torch.heavy (I:=layout₀) r₀ walk.walk (Torch.alive r₀ scene c.here)
  have d₀ : Torch.swing left₀ = change₀ := by rw [Torch.swing,g.rise_eq,g.base_eq]
  have eq := Copper.growth (I:=layout₀) r₀ walk.walk scene c.here
  refine ⟨d₀,?_⟩
  rw [← d₀,eq,Int.toNat_natCast,← c.here,e,
    Flood.early_one scene (R'.own _),Flood.early_one scene (i:=tip b) ?_,Flood.cap_one scene]
  · exact Copper.active (ξ:=ξ) (l₀:=Δ) (y₀:=mark₀) (y:=out) r₀ walk.walk scene c.here ready
  change R'.ofAxis (z'.hubs.hub b.val) = k
  rw [← z'.belongs,z'.hubs.own]
  exact b.prop

end NR15.Flag.Aux.Vessel
