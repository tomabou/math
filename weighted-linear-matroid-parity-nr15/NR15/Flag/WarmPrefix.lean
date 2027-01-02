import NR15.Flag.WarmArchive
import NR15.Flag.WarmOrbit
import NR15.Flag.WarmSchedule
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
      ∀ i ∈ Fold.Core p₂ q₂ \ Fold.Cell p₂ q₂ (pick₂ q₂), Y₀ (α i) = π (Y₂ i))
    (book₂ : Position C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₃
      (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ (((Ridge.index x₂,σ₂,τ₂,code₂),a₂,z₂,ξ₂,Level.count x₂)) pick₂)
      cut₂ z₂ Z₂ G₃ seed₂ J₂ l₂ (Ridge.finish p₂ q₃) T₂ D₂ X₂ H₂ B₂ G₄ w₂)
    (letters : ∀ i < Ridge.finish p₂ q₃, TagTree.Agrees B₂ Z (X₂ (i+1)).limit)


namespace Warm

/-- A slot prefix is replayed without paying for a second application
of its block maps. The constraints on every subinterval are preserved
in the direction required by the old-credit inequality. -/
structure Recalled (x₂ : Cabinet F) (L₁ : Log) (α : Fin M → Fin N)
    (π : (Fin M → F) →ₗ[F] (Fin N → F))
    (T₂ : Mem (Station.Node F M)) (T₀ : Mem (Station.Node F N))
    (D₂ : Mem (Station.Stroke F M)) (D₀ : Mem (Station.Stroke F N)) (n : ℕ) : Prop
    extends Warm.Range x₂ L₁ α π T₂ T₀ n where
  pulse : Debt.Map (Ramp.law D₀) (Ramp.law D₂) 0 0 n

theorem Recalled.more {T₁ : Mem (Station.Node F N)} {D₁ : Mem (Station.Stroke F N)}
    {f g : Station.Menu.Tape F} (u : Recalled x₂ L₁ α π T₂ T₀ D₂ D₀ n)
    (w : Ramp.Preserve n T₀ T₁ D₀ D₁ f g) :
    Recalled x₂ L₁ α π T₂ T₁ D₂ D₁ n := by
  refine ⟨u.toRange.mono w.stage,?_⟩
  have p := w.law (o:=0) (t:=n) (by omega)
  intro s l t q r e h
  exact u.pulse _ _ t _ _ e (p _ _ t _ _ (fun _ _ => rfl) h)

end Warm

include qroot qroot₂ paired₀ retain past₁
theorem common_span :
    0 < end₀ ∧ end₀ ≤ Ridge.finish p₂ q₃ ∧ end₀ ≤ Ridge.finish p q := by
  have a := lifted_time p₂ p past₁.inc retain qroot₂ qroot paired₀
  have e := Lift.pos_base p₂ p past₁.inc retain qroot (Ridge.current (Nat.zero_le (pos p q))).1 paired₀
  refine ⟨?_,a.ge.trans ((regular p₂ q₃).mono (bound_cut p₂ L₁ q₃) le_rfl),
    (regular p q).mono (Meter.base_cap p₂ p L₁ α q) le_rfl⟩
  have p₁ := regular p q
  exact (p₁.start.symm.trans_lt (p₁.inc 0 (Nat.succ_pos _))).trans_le
    (p₁.mono (show 1 ≤ Ridge.base p₂ p L₁ α q by omega) (Meter.base_cap p₂ p L₁ α q))

variable (v₀' : Position C A r₁' pay s V ξ code t₀ pick E Ψ q
      (Sail.peers p q s E ξ Q Y₀ (((Ridge.index x,σ,τ,code),a,z₀,ξ,Level.count x)) pick)
      cut z₀ Z L₂ seed J l 0 T₀ D₀ X₀ z₀ Z L₂ w₀)
    (seeded₀ : Coupled x₂ x E₂ E α π seed₂ seed)
    (limit₀ : seed.limit = seed₂.limit)
local notation "state₁" => ((header₀,live z₀ Z L₂ seed,w₀) : State F)

include v₀' seeded₀ limit₀


include now ready ready₂ cold link book₂ letters
set_option maxHeartbeats 600000 in
theorem restored_prefix (ahead : Ahead p q code.1 t₀ cut end₀) :
    ∃ T D y,
      Inv C A r₁' pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed J l header₀ end₀ T D y ∧
      Warm.replay δ (st₀,state₁) y (rate₀ end₀ + 1) ∧
      Warm.Recalled x₂ L₁ α π T₂ T D₂ D end₀ := by
  obtain ⟨T,D,X,H,G,w,u,v,fee,trace,coupled,echo⟩ :=
    orbit now past₁ ready ready₂ cold qroot qroot₂ paired₀ retain link book₂ letters v₀'
      seeded₀ limit₀ (show end₀ ≤ end₀ from le_rfl)
  have span := common_span past₁ qroot qroot₂ paired₀ retain
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero span.1.ne'
  obtain ⟨q₂,q₀,d,h₂,b,h₀⟩ := concurrent p₂ p past₁.inc retain qroot₂ qroot paired₀
    (show i < end₀ from e.ge)
  refine ⟨_,_,_,⟨ahead,_,_,_,_,_,v,rfl⟩,⟨_,add_le_add fee le_rfl,trace⟩,?_,?_⟩
  · exact Position.synchronized past₁ v book₂ coupled span.2.1 h₂ h₀ b retain e
  apply Pulse.transport
  intro j h
  rw [Nat.zero_add]
  exact echo j h
end NR15.Flag.Aux.Vessel
