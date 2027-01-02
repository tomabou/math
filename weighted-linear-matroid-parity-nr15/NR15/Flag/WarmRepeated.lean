import NR15.Flag.WarmCopies
import NR15.Flag.WarmRelayed
import NR15.Flag.VesselRestored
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
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)
    (prior : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (off : Outside p q₀ d ξ W₁ L₀ u.1.2)
    (retain : ∀ i < n, note u.2 i = note w₀.2 i)
    {w₂ : Cassette.Record F}

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)

local notation "job₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),job₀) : Task F)
local notation "fee₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)
local notation "new₀" => (save (run₀,u))
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "list₀" => (Sail.listing survey₀)



variable {M m₂ : ℕ} {x₂ : Cabinet F} {E₂ : Pullback F M}
  {α : Fin M → Fin N} {π : (Fin M → F) →ₗ[F] (Fin N → F)}
  {W₄ : Chamber.Cell F M m₂} {D₂ : Station.Stroke F M} {page₂ : Note F}
  {action : Row (Warm.Feed F) (State F)}

def Repeated (δ : ℝ) (R h S L : ℕ) (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q : Fold.Slot x) (B' : Mem (Mix.Reg F N))
    (cut : ℕ) (z₀ : Mem Card) (Z : TagTree.Array) (L₂ : Grid F) (seed : Chamber.Cell F N m)
    (J l n : ℕ) (header : Header F)
    (D₀ : Mem (Station.Stroke F N)) (X₀ : Mem (Chamber.Cell F N m)) (B : TagTree.Array)
    (x₂ : Cabinet F) (E₂ : Pullback F M)
    (α : Fin M → Fin N) (π : (Fin M → F) →ₗ[F] (Fin N → F))
    (W₄ : Chamber.Cell F M m₂) (D₂ : Station.Stroke F M)
    (action : Row (Warm.Feed F) (State F)) (request : Warm.Feed F) : Prop :=
  ∃ T₁ D₁ X₁ H₁ G₁ w₁,
    Position C A r pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l (n+1) T₁ D₁ X₁ H₁ B G₁ w₁ ∧
    action request (header,live H₁ B G₁ (X₁ (n+1)),w₁)
      (Ramp.cash δ code.1 R h S L r.sound q (Ramp.law D₁) n 1) ∧
    Coupled x₂ x E₂ E α π W₄ (X₁ (n+1)) ∧ (X₁ (n+1)).limit = W₄.limit ∧
    Pulse.Echo (D₁ n).entry.1 D₂.entry.1 ∧ (∀ i < n, D₁ i = D₀ i) ∧ ∀ i ≤ n, X₁ i = X₀ i

include g v piece prior small ρ means retain
variable (jump : EqualIn (T₀ n) (Chamber.node x E W₀))
    (dye : Paint x s)
    {clock₀ : ℕ} (age : Clock p t₀ clock₀)
include jump dye age
theorem repeat_step
    (stays : u.1.1.2.1 = B)
    (reading : d = false → inventory (note u.2 n) = H)
    (quiet : Untouched run₀ u)
    (coupled : Coupled x₂ x E₂ E α π W₄ W₁)
    (lim : W₁.limit = W₄.limit)
    (echo : Pulse.Echo D.entry.1 D₂.entry.1)
    (charge : ∀ t, fee₀ ≤ t → size (run₀,u) t → action (run₀,page₂) new₀ t) :
    Repeated δ R h S L C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l n header₀ D₀ X₀ B x₂ E₂ α π W₄ D₂ action (run₀,page₂) := by
  obtain ⟨_,_,e⟩ := piece.issued
  have outside := protected_at r₁' g quiet e
  obtain ⟨after,eq,sizes,bound⟩ :=
    restored (σ:=σ) (τ:=τ) (G:=G) g v piece prior small ρ means outside retain jump dye age stays reading
  refine ⟨_,_,_,_,_,_,after,?_⟩
  simp only [store,ite_true]
  have called := charge _ bound sizes
  rw [eq] at called
  exact ⟨called,coupled,lim,echo,(fun i h => by simp [h.ne]),fun i h => by simp [show i ≠ n+1 by omega]⟩
end NR15.Flag.Aux.Vessel


