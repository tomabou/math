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

include past
theorem File.local_axis : W₃.pivot ∈ Fold.Core p₂ q₂ := by
  obtain ⟨U,H,fu,D,R,p,h,P,T,z,q,k,u,d,ne,θ,b,c,best,mans,spec,kept,
    data₀,data₁,packet₀,packet₁,limit₀,limit₁,D₀,X₀,ws,hs,front,post,side,start⟩ := past.dark.1
  rw [front]
  exact c.identity u

include env match₀ walk walk₂ dye dye₂
theorem Companion.black_echo
    (chosen : Near x E (X₀ n) W₀)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ false W₀ W₁ D B n J l
      (D₀ (n-1)) (B' n) u)
    (side : (note u.2 n).1.2.1.1 = page₂.1.2.1.1)
    (receipt : Relayed x₂ x E₂ E α π W₄ W₁) :
    Coupled x₂ x E₂ E α π W₄ W₁ ∧ W₁.limit = W₄.limit ∧
      Pulse.Echo D.entry.1 (D₂ n).entry.1 := by
  have input := match₀.near past.near chosen
  obtain ⟨shift,message⟩ :=
    echoed_black r₂ walk₂ dye₂ r₁' walk dye env.growth env.aligned env.step
      (env.stamps _ _ env.step) env.width input.shift past.saved.issued piece.written.issued
      input.axis past.local_axis side
  exact ⟨receipt.ready shift,receipt.limit,message⟩

end NR15.Flag.Aux.Vessel

