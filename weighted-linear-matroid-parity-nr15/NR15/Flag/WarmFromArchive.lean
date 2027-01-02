import NR15.Flag.WarmPrefix
import NR15.Flag.WarmFirst
import NR15.Flag.VesselStart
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
    {alt : Alt A}
    {clock₀ R₂ h₂ S₂ L₃ J₂ l₂ clock₂ : ℕ}
    {σ₂ τ₂ : Mem ℕ}
    {G₀ G₂ G₃ G₄ : Grid F}
    {q₃ q₄ : Fold.Slot x₂}
    {H₂ : Mem Card} {w₂ : Cassette.Record F}
    {seed₂ : Chamber.Cell F M m₂} {cut₂ : ℕ}
    {X₂ : Mem (Chamber.Cell F M m₂)}
open NR53.Branched.Rescan.Period
open Bottom
variable (now : Atlas δ C A r₁' pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (past₁ : Atlas δ C A₂ r₂ pay₂ s₂ V₂ ξ₂ σ₂ τ₂ code₂ t₂ pick₂ E₂ Ψ₂ alt₂ R₂ h₂ S₂ L₃ J₂ l₂ clock₂)
    (ready : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut G₀)
    (ready₂ : Supply a₂ p₂ q₃ V₂ s₂ E₂ Ψ₂ ξ₂ Y₂ P₂ Q₂ code₂ t₂ z₂ Z₂ cut₂ G₂)
    (cold : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)


local notation "state₀" => ((header₀,live H Z L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,fun _ _ => 0),state₀) : Task F)
local notation "chart₂" => ((Ridge.index x₂,σ₂,τ₂,code₂) : Sail.Chart F)
local notation "agenda₂" => ((chart₂,a₂,z₂,ξ₂,Level.count x₂) : Sail.Agenda F)
local notation "crew₂" => (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ agenda₂ pick₂)
local notation "past₂" => (note (Prod.snd w₂) n)

local notation "end₀" => (Ridge.time p q (Ridge.base p₂ p L₁ α q))
local notation "rate₀" => (Warm.tally δ (Prod.fst code) R h S L p q)
local notation "st₀" => ((end₀,Prod.fst L₁,Prod.snd w₂) : Warm.Control F)
variable (qroot : Ridge.root p q)
    (qroot₂ : Ridge.root p₂ q₃)
    (paired₀ : Ridge.paired p₂ p L₁ α q₃ q)
    (retain : Retained x₂ x L₁ α hits)
    (link : ∀ q₂ q₀, under p₂ q₃ q₂ → under p q q₀ → Lift p₂ p L₁ α q₂ q₀ →
      Companion p₂ p L₁ hits α π q₂ q₀ t₂ t₀ pick₂ pick E₂ E s₂ s
        a₂ a code₂ code Q₂ Q z₂ z₀ ∧
      ∀ i ∈ Fold.Core p₂ q₂, Y₀ (α i) = π (Y₂ i))
    (book₂ : Position C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₃
      (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ (((Ridge.index x₂,σ₂,τ₂,code₂),a₂,z₂,ξ₂,Level.count x₂)) pick₂)
      cut₂ z₂ Z₂ G₃ seed₂ J₂ l₂ (Ridge.finish p₂ q₃) T₂ D₂ X₂ H₂ B₂ G₄ w₂)

    (tags : TagTree.Agrees B₂ Z (Zone.base code₂.1 clock₂ 0))
    (first : Beat p q q₀ false 0) (first₂ : Beat p₂ q₃ q₂ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (skiff₂ : Skiff a₂ p₂ q₂ s₂ V₂ E₂ code₂ t₂ pick₂ z₂ Z₂ Y₂ Q₂ seed₂)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)

local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ G₀)

local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r₁' pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z tests₁ seed J l header₀)


local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)

include past₁ book₂ tags in
theorem preserved_tags (i) (h : i < Ridge.finish p₂ q₃) :
    TagTree.Agrees B₂ Z (X₂ (i+1)).limit := by
  have z := actual h
  obtain ⟨_,_,b⟩ := book₂.record_at h z
  exact tags.small (b.cap.trans (Zone.before (rank_small past₁.means.dims p₂ _) (past₁.age.limit _)))

include now past₁ ready ready₂ first first₂ skiff skiff₂ clear
include qroot qroot₂ paired₀ retain link book₂ tags

set_option maxHeartbeats 750000 in
theorem from_archive (ahead : Ahead p q code.1 t₀ cut end₀) :
    ∃ T D y,
      inv₁ end₀ T D y ∧
      Warm.replay δ (st₀,start₁) y (rate₀ end₀ + 1) ∧
      Warm.Recalled x₂ L₁ α π T₂ T D₂ D end₀ := by
  have pos := (common_span past₁ qroot qroot₂ paired₀ retain).1
  obtain ⟨v,w,d,u,k,g⟩ := concurrent p₂ p past₁.inc retain qroot₂ qroot paired₀ pos
  obtain ⟨rfl,_⟩ := u.unique first₂
  obtain ⟨rfl,_⟩ := g.unique first
  obtain ⟨env,h⟩ := link _ _ first₂.sub first.sub k
  obtain ⟨paired,lim⟩ := env.launch now past₁ ready ready₂ first first₂ skiff skiff₂ h
  have prior := now.started ready first skiff clear
  have start := seeded first skiff (now.hears ready first skiff clear)
  refine restored_prefix now past₁ ready ready₂ start qroot qroot₂ paired₀ retain ?_ book₂
    (preserved_tags past₁ book₂ tags) prior paired lim ahead
  intro q₂ q₀ w w' b
  obtain ⟨a,y⟩ := link _ _ w w' b
  exact ⟨a,fun i m => y i (mem_sdiff.mp m).1⟩

end NR15.Flag.Aux.Vessel
