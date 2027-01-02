import NR15.Flag.WarmToken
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
local notation "bot₀" => (Fold.bot q₀)
local notation "pre₀" => (Chamber.Cell.pivot W₀)
local notation "hub₀" => (Fold.hub (Profile.sound r₀) q₀)
local notation "now₀" => (wageOn N x (bot₀+1))
local notation "top₀" => (wageOn N x bot₀ hub₀)
local notation "change₀" => (top₀-now₀ hub₀)
local notation "charge₀" => (now₀ hub₀,now₀ pre₀,Pale.cap x bot₀ (bot₀+1) hub₀)
local notation "stamp₀" => (Wharf.beginAt aim₀)

variable {v : Note F}
local notation "shift₀" => (Chamber.Cell.shift W₀)
local notation "fee₀" => (Prod.snd (Prod.fst (Prod.snd (Prod.fst v))))
local notation "box₀" => (Prod.fst (Prod.fst (Prod.snd (Prod.fst v))))
local notation "mark₀" => (Wharf.pin aim₀)
local notation "exec₀" => (Bundle.delivery box₀ stamp₀ (Int.toNat change₀))
local notation "input₀" => (Prod.fst (Prod.fst (Prod.fst (Prod.fst v))))
local notation "bid₀" => (Prod.fst (Prod.fst (Prod.fst (Prod.snd v))))
local notation "last₀" => (Fold.top q₀)
local notation "net₀" => (wageOn N x last₀ hub₀ - top₀)
local notation "max₀" => (Pale.cap x last₀ bot₀ hub₀)
local notation "init₀" => (Chamber.Cell.packet W₀)

private theorem job_ext {u : Hearth.Job F} {se : Wharf.Form F}
    {a : Torch.Page F} (x : u.1.1 = se) (y : u.1.2.1 = a) (z : u.1.2.2.2.2 = B)
    (w : u.2.1 = ξ) (r : u.2.2 = Δ) :
    u = ((se,a,u.1.2.2.1,u.1.2.2.2.1,B),ξ,Δ) := by
  rw [← x,← y,← z,← w,← r]

include r₀ walk dye
theorem black_quote (e : stored C A r₀ pay s V ξ code t₀ pick q₀ false W₀ W₁ B Z₁ v D E) :
    W₁.shift = shift₀ + change₀ ∧
    D.entry.1 = Core.View.trigger (exec₀,charge₀,fee₀,mark₀) shift₀ := by
  unfold stored at e
  simp only [Bool.false_eq_true,ite_false] at e
  obtain ⟨w,b,_,names,boat,page,l,r,t⟩ := e
  have k := job_ext (u:=input₀) boat page b names l
  have g := black_token (p:=r₀.sound) (G:=input₀.1.2.2.1) (ξ:=ξ) (Δ:=W₀.shift)
    r₀ walk dye w input₀.1.2.2.2.1
  rw [r,page,g.1,t,k]
  exact ⟨rfl,g.2⟩

end NR15.Flag.Aux.Vessel
