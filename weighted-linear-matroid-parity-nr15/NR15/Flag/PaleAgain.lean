import NR15.Flag.PaleFile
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

section
include r₁' means keys₀ ticket uid₁ packet₁ cold in
theorem nonconflicting :
    ∀ i < Bundle.count X.1.2.1.1, Bundle.name X.1.2.1.1 i ≠ (Brine.pass X).1.2.2 := by
  have h : (Brine.pass X).1.2.2 = ξ (hub₀).val := by
    rw [Brine.pass,input_hub r₁' ticket,uid₁]
  rw [packet₁,h]
  intro i m u
  have b := means.outside (q:=q₀) keys₀ hub₀
  apply b
  rw [← u]
  exact cold.active (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr m,.inl rfl⟩))

include past env coupling
theorem Companion.handle_eq
    (pk : W₃.packet = (Batch.handle Y₂₂).1)
    (a₂ : X.1.2.1.1 = W₀.packet) (pin : X.1.2.1.2 = Wharf.pin now₀ + 1) :
    X.1.2.1 = (ask₂).1.2.1 := by
  have e : Wharf.pin now₀ = Wharf.pin old₀ := by
    rw [Wharf.pin,Wharf.pin,env.base]
    exact congrArg (fun j => Zone.mark j (Wharf.base old₀)) env.width
  exact Prod.ext (a₂.trans (coupling.packet.trans pk))
    (pin.trans ((congrArg (·+1) e).trans (past.white (p₂:=p₂)).2.2.1.symm))

include r₁' lim means keys₀ cold leaves cal cal₂ inc dye ticket uid₁ packet₁ choose₁ low₁ tree₁ table₁ prior₁
theorem Companion.reissue
    {src : ℕ → Fin m₂}
    (oldLayout : Layout p₂ q₂ I)
    (pk : W₃.packet = (Batch.handle Y₂₂).1)
    (pq : W₄.packet = (Batch.run Y₂₂).1.1)
    (pt : W₃.limit = Batch.base Y₂₂)
    (ps : W₄.limit = Batch.base Y₂₂ + Batch.width Y₂₂)
    (shape : Batch.Shape port₂ right₂ Y₂₂ src)
    (flow : Roll a₂ x₂ A₂ job₂ f₂ pay₂ s₂ V₂ hub₂ (Fold.bot q₂) port₂ (Fold.top q₂) right₂)
    (fill : Filled a₂ p₂ q₂ I Y₂₂ src) :
    Batch.Duplicate L₁.1 Y₂₂ Y₀₀ ∧
    (Batch.run Y₀₀).1.2 = B ∧
    ∃ (D₁ : Ledger F N (Fin m)) (src' : ℕ → Fin m),
      Roll a x A job f pay s V hub₀ (Fold.bot q₀) port₀ (Fold.top q₀) D₁ ∧
      Cloned α right₂ D₁ ∧ Batch.Shape port₀ D₁ Y₀₀ src' ∧ Filled a p q₀ I₁ Y₀₀ src' ∧
      Bundle.Resides D₁ (Batch.run Y₀₀).1.1 Fin.val (Batch.run Y₀₀).1.2
        (Batch.base Y₀₀+Batch.width Y₀₀) (height p q₀ false+4) := by
  have old := past.saved.ready.inside
  have base := cold.ready.inside
  rw [show W₃.level = Fold.bot q₂ from past.saved.place,
    show W₃.pivot = hub₂ from past.saved.tip] at old
  rw [show W₀.level = Fold.bot q₀ from cold.level,cold.axis] at base
  have post := (past.white (p₂:=p₂)).2.2.2
  rw [pq] at post
  have e : X.1.2.1 = (ask₂).1.2.1 := env.handle_eq past coupling pk packet₁ choose₁
  have g := table₁
  rw [← uid₁] at g
  have b : Function.Injective (fun i : Fin N => X.2.1 i.val) := by
    rw [uid₁]; exact means.injective keys₀
  have u := nonconflicting (r₁':=r₁') means keys₀ cold ticket packet₁ uid₁
  obtain ⟨dup,w⟩ := Ivory.replayed (l:=height p q₀ false) r₂ r₁' env.growth env.aligned env.step env.leg
    cal₂ oldLayout prior₁ ticket post old base coupling.data cal inc flow shape fill env.shade dye g e
    (low₁.trans (lim.trans pt)) u b tree₁ (by rw [packet₁,low₁];exact cold.evidence)
    (by rw [low₁];exact leaves)
  refine ⟨dup,?_,w⟩
  have m : Batch.old Y₀₀ = B := tree₁
  rw [← m]
  apply dup.tags
  rw [m,← ps]
  exact (past.white (p₂:=p₂)).2.1

end
open NR53.Branched.Rescan.Period
variable (broad : Bound.Broad N x)
    (broad₂ : Bound.Broad M x₂) (now : Profile a x job f)
    {src : ℕ → Fin m₂} {src' : ℕ → Fin m}
    {d₁ : Ledger F N (Fin m)}

include now env past walk₂ walk broad₂ broad inc cold coupling
theorem Companion.relayed
    (shape : Batch.Shape port₂ right₂ Y₂₂ src)
    (flow : Roll a₂ x₂ A₂ job₂ f₂ pay₂ s₂ V₂ hub₂ (Fold.bot q₂) port₂ (Fold.top q₂) right₂)
    (roof : W₄ = Flood.roof p₂ q₂ W₃.physical W₃.value shape W₄.shift)
    (bill : Batch.Shape port₀ d₁ Y₀₀ src')
    (copied : Cloned α right₂ d₁)
    (dup : Batch.Duplicate L₁.1 Y₂₂ Y₀₀) (shift : ℤ) :
    Relayed x₂ x E₂ E α π W₄ (Flood.roof p q₀ W₀.physical W₀.value bill shift) := by
  have g : W₃.level = Fold.bot q₂ := past.saved.place
  have g' : W₀.level = Fold.bot q₀ := cold.level
  have k : W₃.pivot = hub₂ := past.saved.tip
  have k' : W₀.pivot = hub₀ := cold.axis
  have e : ∀ i ∈ Level.cell x₂ W₃.level W₃.pivot, i ∈ Fold.Body p₂ q₂ := by
    rw [g,k];exact fun i h => Fold.shrink p₂ q₂ (Fold.in_core.mpr h)
  have al := Coupled.aligned env.exchange (g.symm ▸ Fold.depth p₂ q₂)
    (by rw [g,g'];exact env.step.length p₂ p) e past.saved.ready coupling cold.ready
  have ph := al.physical
  have old := past.saved.ready.inside
  have ws := past.saved.ready.physical
  have arms := past.saved.ready.under
  have new := cold.ready.inside
  rw [g,k] at ph old ws arms
  rw [g',k'] at new
  have money := Cloned.at_below env.growth env.aligned env.step env.shade old new coupling.data
  have y := env.step.aligned_roof p₂ p env.growth env.aligned r₂.sums now.sums
    (walk₂.exact p₂ broad₂ env.growth) (walk.exact p broad inc) ws
    (fun i h => ph i (Fold.in_core.mp h)) arms shape bill (flow.check old)
    coupling.data copied dup.width_eq al.arms (fun i j h => (money i j h).2) W₄.shift shift
  have live := past.endAt
  rw [roof] at live
  rw [roof]
  exact Aligned.at_top env.exchange live env.growth env.aligned env.step y rfl rfl rfl rfl
    dup.packets copied (congrArg₂ Nat.add dup.base_eq dup.width_eq)

end NR15.Flag.Aux.Vessel
