import NR15.Flag.WarmRepeated
import NR15.Flag.WarmRefresh
import NR15.Flag.WarmBefore
import NR15.Flag.WarmRefit
import NR15.Flag.WarmRegistered
import NR15.Flag.WarmResponse
import NR15.Flag.WarmCopies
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
variable (past : File C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₂ false n T₂ D₂ P₂ z₂
    B B₂ Z₂ page₂ W₂ W₃ W₄)
    (match₀ : Coupled x₂ x E₂ E α π W₂ (X₀ n))
    (box₂ : Subtable P₂ ξ₂ Q₂ Y₂)
    (box : Subtable (B' n) ξ Q Y₀)
    (moving : ∀ i ∈ Fold.Core p₂ q₂ \ Fold.Cell p₂ q₂ (pick₂ q₂), Y₀ (α i) = π (Y₂ i))
    (heavy : Beat p q q₀ false n)
    (ok : NR15.Root.TF.Sound F C)
    {U₁ H₁ : Type} [Fintype U₁]
    {D' : Skew.Family F (Fin N) U₁} {R' : Hubs D' H₁}
    {p' : Fin N → ℤ} {h' : Fin N → Pile F}
    {P' : H₁ → FamilyOut F (Fin N)} {T' : Set H₁}
    {z' : Layer R' p' s h' P'} {q' : z'.Tops → Tagged F (Fin N) (Fin m)} {k' : H₁}
    {b' : ↥(TF.Children z' k')}
    (c : Bottom p q₀ A job f pay V T' z' q' k')
    (best : Best p q₀ z' k' b')
    (tip₁ : tip b' = pick q₀)


    {D₁' : ChildrenAt z' k' → Ledger F N (Fin m)}
    {θ₁ : ∀ l, (D₁' l).Slot → Fin N}
    {F₀ : Fin N → Fin N → F} {F₁ : ∀ l, Fin (D₁' l).n → Fin N → F}
    (board : Boarded r₁' q₀ V b' H (Sail.heading code p t₀ pick q₀) B E ξ t₀ (X₀ n)
      (B' n) D₁' θ₁ F₀ F₁)
local notation "ship₀" => (Sail.sailing a H now₀ q₀)
local notation "paper₀" => (Torch.paper a q₀ (Torch.pairs a q₀) false)
local notation "shift₀" => (Chamber.Cell.shift (X₀ n))
local notation "row₀" => (L₀ (Torch.code (Fin.val q₀) false))
local notation "job₀" => (((ship₀,paper₀,G,row₀,B),ξ,shift₀) : Hearth.Job F)
local notation "req₀" =>
  (((job₀,Torch.audience q₀ false,S*h,l),L₀) : Hearth.Demand F)
local notation "reply₂" => (Prod.snd (Prod.fst page₂))
local notation "send₀" => ((req₀,reply₂) : Warm.Request F)
local notation "addr₀" => (Wharf.addr ship₀ D₁' Bottom.name)
local notation "begin₀" => (Wharf.beginAt now₀)
local notation "enter₀" => (Core.View.enter (Fold.bot q₀) D₁' b' F₀ F₁
    (Wharf.target ship₀) shift₀ begin₀)

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "state₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),state₀) : Task F)
local notation "fee₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)
local notation "input₀" => ((demand run₀,reply₂) : Warm.Request F)
local notation "renew₀" => (black run₀ (Warm.dark input₀))

variable (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (real : Torch.Actual p E Ψ)
    (link : E (Fold.bot q₀) = (E (Fold.bot q₀+1)).comp (Shadow.back z'))
    (bow : Bow a p q₀ s V E Ψ ξ code t₀ pick H B L₀ (X₀ n))
variable {clock₀ : ℕ}
    (age : Clock p t₀ clock₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0)


local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "boat₀" => (Sail.sailing a H aim₀ q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)

variable (outside : Vessel.OutsideData p q V s E Y₀ Q code t₀ z₀ Z cut)
    (linked : Ridge.Linked p q pick)

open NR53.Branched.Rescan.Period
variable
    (broad : Bound.Broad N x)
    (dims : N ≤ code.1) (high : m ≤ code.1)
    (leaves : Identifies a Z m) (size : m ≤ cut)
    (bound : ∀ i : Fin N, Epoch.raw code i.val < 3*code.1)
    (inj : Function.Injective (fun i : Fin N => Epoch.raw code i.val))
    (cold : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "inputs₀" => (arriving s ξ Q first₀ p q₀ (pick q₀) Y₀)

include v env heavy past match₀ box₂ box moving ok c dye dye₂ walk walk₂
include stamp focus ρ means real link best tip₁
include age cal inc outside broad high leaves size bound inj cold
theorem repeat_heavy (index : B' n = inputs₀) :
    Repeated δ R h S L C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l n header₀ D₀ X₀ B x₂ E₂ α π W₄ (D₂ n) (Warm.copies δ) (run₀,page₂) := by
  have bw := selected_bow v age cal inc dye heavy means.dims cold c best tip₁
  obtain ⟨D,t,F₀,F₁,y⟩ :=
    embark_before v dye heavy outside walk broad means.dims high leaves size bound inj c best tip₁ bw age
  rw [← index] at y
  obtain ⟨W,D₁,price,stays,quiet,piece,coupled,lim,echo⟩ :=
    refresh_black (G:=G) stamp focus v walk walk₂ dye dye₂ env past match₀ box₂ box moving
      heavy ok c best tip₁ y ρ means real link bw
  have reading : inventory (note (renew₀).2 n) = H := by
    rw [inventory,show (note (renew₀).2 n).1 = _ from latest_black run₀ (Warm.dark input₀)]
    rfl
  exact repeat_step (page₂:=page₂) (G:=G) heavy v piece y.selected.same bw.bound ρ means
    (fun i h => retained_black run₀ (Warm.dark input₀) h)
    (y.selected.boundary heavy v.index rfl) dye age stays (fun _ => reading)
    quiet coupled lim echo (fun t h s => ⟨_,⟨_,h,price,rfl⟩,s,rfl⟩)

end NR15.Flag.Aux.Vessel


