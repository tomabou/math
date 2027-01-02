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


structure Companion (p₂ : Level.Sound M x₂) (p : Level.Sound N x)
    (L₁ : Log) (hits : Set (Fin M))
    (α : Fin M → Fin N) (π : (Fin M → F) →ₗ[F] (Fin N → F))
    (q₂ : Fold.Slot x₂) (q₀ : Fold.Slot x)
    (t₂ : Fold.Slot x₂ → ℕ) (t₀ : Fold.Slot x → ℕ)
    (pick₂ : Fold.Slot x₂ → Fin M) (pick : Fold.Slot x → Fin N)
    (E₂ : Pullback F M) (E : Pullback F N) (s₂ : Fin M → ℤ) (s : Fin N → ℤ)
    (a₂ a : Fold.Panel F) (code₂ code : Epoch.Codes)
    (Q₂ : Mix.Reg F M) (Q : Mix.Reg F N) (z₂ z₀ : Mem Card) : Prop where
  growth : Growing M x₂ 0
  aligned : Retained x₂ x L₁ α hits
  step : Lift p₂ p L₁ α q₂ q₀
  stamps : ∀ i j, Lift p₂ p L₁ α i j → t₀ j = t₂ i
  choice : pick q₀ = α (pick₂ q₂)
  width : code.1 = code₂.1
  leg : Legs x₂ L₁ α a₂ a code₂ code
  shade : ∀ i, Aux.survives x₂ L₁ i → s (α i) = s₂ i
  exchange : Exchange x₂ x p₂ q₂ q₀ E₂ E α π
  supplied : Supplied p₂ p L₁ α π q₂ q₀ Q₂ Q code₂ z₂ z₀

variable (env : Companion p₂ p L₁ hits α π q₂ q₀ t₂ t₀ pick₂ pick E₂ E s₂ s
    a₂ a code₂ code Q₂ Q z₂ z₀)
local notation "old₀" => (Sail.heading code₂ p₂ t₂ pick₂ q₂)
local notation "now₀" => (Sail.heading code p t₀ pick q₀)

include env
theorem Companion.last : Wharf.last now₀ = Wharf.last old₀ := by
  change previous code.1 p t₀ q₀ = previous code₂.1 p₂ t₂ q₂
  rw [env.width,env.step.before_pin p₂ p env.growth env.aligned env.stamps]

theorem Companion.base : Wharf.base now₀ = Wharf.base old₀ := by
  change address code.1 p t₀ q₀ = address code₂.1 p₂ t₂ q₂
  rw [env.width,env.step.base_pin p₂ p env.growth env.aligned env.stamps]

theorem Companion.beginAt : Wharf.beginAt now₀ = Wharf.beginAt old₀ := by
  rw [Wharf.beginAt,Wharf.beginAt,env.base]
  exact congrArg (fun j => Zone.openAt j (Wharf.base old₀)) env.width

end NR15.Flag.Aux.Vessel
