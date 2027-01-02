import NR15.Flag.VesselNear
import NR15.Flag.VesselOutside
import NR15.Flag.HarborSeam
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


open Bottom
variable {clock₀ : ℕ}
    (age : Clock p t₀ clock₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
    (heavy : Beat p q q₀ false n)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "boat₀" => (Sail.sailing a H aim₀ q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)

def credit (a : Fold.Panel F) (p : Level.Sound N x) (q : Fold.Slot x) (i : Fin N) :=
  Bottom.part (a,q.val) i.val
    (fun j => if h : j < (Level.directory x).1 then Bottom.limit p ⟨j,h⟩ else 0)

/-- The selected cell when a heavy task is about to be executed. -/
structure Bow (a : Fold.Panel F) (p : Level.Sound N x) (r : Fold.Slot x)
    (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (H : Mem Card) (B : TagTree.Array) (L : Grid F) (b : Chamber.Cell F N m) : Prop where
  signed : Landed x V s (Fold.bot r+1) (pick r)
    (Bottom.fromBook (a,r.val) H (pick r).val) B
    (Wharf.beginAt (Sail.heading code p t₀ pick r)) (credit a p r (pick r)) b
  list : b.packet = Wharf.target (Sail.sailing a H (Sail.heading code p t₀ pick r) r)
  bound : b.limit ≤ Wharf.beginAt (Sail.heading code p t₀ pick r)
  hears : ∀ i v, Chamber.content x E s (fun i => ξ i.val) b false i v →
    Torch.Hears p Ψ r false L i v

def Seeded (a : Fold.Panel F) (p : Level.Sound N x) (q : Fold.Slot x)
    (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (H : Mem Card) (B : TagTree.Array) (L : Grid F) (b : Chamber.Cell F N m) :=
  ∀ r, Beat p q r false 0 → Bow a p r s V E Ψ ξ code t₀ pick H B L b

include v heavy in
theorem at_head (h : n=0)
    (t : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed) :
    Bow a p q₀ s V E Ψ ξ code t₀ pick H B L₀ (X₀ n) := by
  obtain ⟨rfl,rfl,rfl⟩ := v.initial h
  subst n
  rw [v.seed]
  exact t _ heavy

include v heavy in
theorem predecessor (a₀ : 0<n) :
    ∃ u, Ridge.line p q₀ u ∧
      Coffer p code.1 t₀ s ξ E V Ψ u (late u) (X₀ n) (D₀ (n-1)) B L₀ ∧
      H u.val = Chamber.card ((a,u.val),(X₀ n).packet) := by
  rcases heavy.locate_prev a₀ with ⟨e,_⟩|⟨_,u,z,a₁⟩
  · contradiction
  exact ⟨_,z,v.latest a₀ _ _ a₁⟩

end NR15.Flag.Aux.Vessel
