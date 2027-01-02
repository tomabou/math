import NR15.Flag.WarmBlackQuote
import NR15.Flag.WarmPaleQuote
import NR15.Flag.WarmWage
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
local notation "aim₀" => (Sail.heading code (Profile.sound r₀) t₀ pick q₀)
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

variable {M m' : ℕ} {x' : Cabinet F} {U' : Type} {a' : Fold.Panel F}
    {job' : Reprice.Task U' M} {f' : Fin m' → U'} {pay' : Fin m' → ℤ}
    {q' : Fold.Slot x'} {code' : Epoch.Codes}
    {t' : Fold.Slot x' → ℕ} {pick' : Fold.Slot x' → Fin M}
    {A' : Matrix (Fin M) (Fin M) F} {V' : Publication F M (Fin m')}
    {s' : Fin M → ℤ} {E' : Pullback F M} {ξ' : Mem ℕ} {alt' : Alt A'}
    {W₀' W₁' : Chamber.Cell F M m'} {v v' : Note F}
    {D' : Station.Stroke F M} {B' Z' : TagTree.Array}
    (r' : Profile a' x' job' f')
    (walk' : Tide x' A' job' f' pay' s' V' alt' E' 0)
    (dye' : Paint x' s')
    {α : Fin N → Fin M} {L₁ : Log} {hits : Set (Fin N)}
    (g₀ : Growing N x 0) (a₀ : Retained x x' L₁ α hits)
    (lift : Lift r₀.sound r'.sound L₁ α q₀ q')
    (since : t' q' = t₀ q₀) (room : code'.1 = code.1)
    (sh : W₀'.shift = W₀.shift)
local notation "p₀" => (Profile.sound r₀)
local notation "p₁" => (Profile.sound r')
local notation "aim₁" => (Sail.heading code' p₁ t' pick' q')
local notation "hub₀" => (Fold.hub p₀ q₀)
local notation "hub₁" => (Fold.hub p₁ q')
local notation "bot₀" => (Fold.bot q₀)
local notation "bot₁" => (Fold.bot q')
local notation "last₀" => (Fold.top q₀)
local notation "last₁" => (Fold.top q')

include r₀ r' g₀ a₀ lift room since

theorem same_base : Wharf.base aim₁ = Wharf.base aim₀ := by
  change address code'.1 p₁ t' q' = address code.1 p₀ t₀ q₀
  rw [address,address,lift.level p₀ p₁ g₀ a₀,room,since]

theorem same_stamp : Wharf.beginAt aim₁ = Wharf.beginAt aim₀ := by
  rw [Wharf.beginAt,Wharf.beginAt,same_base (pick:=pick) (pick':=pick') r₀ r' g₀ a₀ lift since room]
  exact congrArg (fun j => Zone.openAt j (Wharf.base aim₀)) room

theorem same_pin : Wharf.pin aim₁ = Wharf.pin aim₀ := by
  rw [Wharf.pin,Wharf.pin,same_base (pick:=pick) (pick':=pick') r₀ r' g₀ a₀ lift since room]
  exact congrArg (fun j => Zone.mark j (Wharf.base aim₀)) room

omit room since in
theorem same_low : wageOn M x' (Fold.bot q') hub₁ = wageOn N x (Fold.bot q₀) hub₀ := by
  rw [lift.pin]
  exact (lift.bottom_wage p₀ p₁ g₀ a₀ (Fold.bottom p₀ q₀)).symm

include sh walk walk'

theorem echoed_white
    (e : stored C A r₀ pay s V ξ code t₀ pick q₀ true W₀ W₁ B Z₁ v D E)
    (e' : stored C A' r' pay' s' V' ξ' code' t' pick' q' true W₀' W₁' B' Z' v' D' E')
    (packet : W₀'.packet = W₀.packet) :
    W₁'.shift = W₁.shift ∧ Pulse.Echo D'.entry.1 D.entry.1 := by
  have b := pale_quote r₀ walk e
  have t := pale_quote r' walk' e'
  have l := same_low r₀ r' g₀ a₀ lift
  have h : wageOn M x' last₁ hub₁ = wageOn N x last₀ hub₀ := by
    rw [lift.pin]
    exact (lift.top_wage p₀ p₁ g₀ a₀ (Fold.home p₀ q₀)).symm
  rw [b.1,b.2,t.1,t.2,sh,h,l,packet,Pale.cap,Pale.cap,h,l]
  exact ⟨rfl,pale_echo _ rfl rfl⟩

include dye dye' in
theorem echoed_black
    (e : stored C A r₀ pay s V ξ code t₀ pick q₀ false W₀ W₁ B Z₁ v D E)
    (e' : stored C A' r' pay' s' V' ξ' code' t' pick' q' false W₀' W₁' B' Z' v' D' E')
    (pin : W₀'.pivot = α W₀.pivot)
    (here : W₀.pivot ∈ Fold.Core p₀ q₀)
    (sheet : v'.1.2.1.1 = v.1.2.1.1) :
    W₁'.shift = W₁.shift ∧ Pulse.Echo D'.entry.1 D.entry.1 := by
  have b := black_quote r₀ walk dye e
  have t := black_quote r' walk' dye' e'
  have l := same_low r₀ r' g₀ a₀ lift
  have w := lift.ends p₀ p₁ g₀ a₀
  have h : wageOn M x' (bot₁+1) hub₁ = wageOn N x (bot₀+1) hub₀ := by
    rw [lift.pin]
    exact (w.rate _ (Fold.bottom p₀ q₀)).symm
  have m : wageOn M x' (bot₁+1) W₀'.pivot = wageOn N x (bot₀+1) W₀.pivot := by
    rw [pin]
    exact (w.rate _ here).symm
  have z := same_stamp (pick:=pick) (pick':=pick') r₀ r' g₀ a₀ lift since room
  rw [b.1,b.2,t.1,t.2,sh,h,l,m,sheet,z,Pale.cap,Pale.cap,h,l]
  exact ⟨rfl,dark_echo _ rfl rfl⟩

end NR15.Flag.Aux.Vessel

