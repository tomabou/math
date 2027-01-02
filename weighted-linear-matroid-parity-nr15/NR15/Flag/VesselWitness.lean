import NR15.Flag.HarborFire
import NR15.Flag.HarborIce
import NR15.Flag.VesselCoffer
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

/-- The geometric evidence behind a saved lower-stage response.
All dependences on its input layer are local to the slot. -/
def Black (r : Profile a x job f) (q₀ : Fold.Slot x) (A : Matrix (Fin N) (Fin N) F)
    (pay : Fin m → ℤ) (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (J : Relay.Solver F) (boat : Wharf.Route)
    (Z : TagTree.Array) (H : Mem Card)
    (W₀ W₁ : Chamber.Cell F N m) (u : Copper.Reply F)
    (E : Pullback F N) (D₀ : Station.Stroke F N) : Prop :=
  ∃ (U H' : Type) (_ : Fintype U) (D : Skew.Family F (Fin N) U) (R : Hubs D H')
    (p' : Fin N → ℤ) (h₀ : Fin N → Pile F) (P : H' → FamilyOut F (Fin N)) (T : Set H')
    (z : Layer R p' s h₀ P) (q : z.Tops → Tagged F (Fin N) (Fin m)) (k : H')
    (b : ↥(TF.Children z k)) (d : ↥(TF.Children z k) → Ledger F N (Fin m))
    (w : Nonempty (TF.Wing d b)) (θ : ∀ l, (d l).Slot → Fin N),
  let n := Wharf.beginAt boat
  let i : Wharf.Form F := (((a,q₀.val),n,H),boat)
  letI := w
  ∃ (c : Core.View d b (Wharf.addr i d Bottom.name) n u.1.1),
  Bottom r.sound q₀ A job f pay V T z q k ∧
  Bottom.Best r.sound q₀ z k b ∧
  (∀ l, Manifest x V s (Fold.bot q₀+1) (Bottom.tip l) (d l)
    (Bottom.fromBook (a,q₀.val) H (Bottom.name l)) Z n
      (Bottom.amount r q₀ z k (Bottom.limit r.sound) l) (θ l)) ∧
  Wharf.Spec i d Bottom.name b (rank r.sound q₀) ∧
  Bottom.Keeps r q₀ (Bottom.limit r.sound) q d b J Z boat n H u c ∧
  W₀.data = d b ∧ W₁.data = c.result ∧ W₀.packet = Wharf.target i ∧
  W₁.packet = (Core.block u.1.1 n u.2.1 Z (h₀ (R.hub k)).1).1 ∧
  W₀.limit = n ∧ W₁.limit = n+c.result.n ∧
  ∃ (W : Fin N → Fin N → F) (X : ∀ l, Fin (d l).n → Fin N → F),
    (∀ l : ↥(TF.Children z k), Physical x s (Fold.bot q₀+1) (Bottom.tip l) W) ∧
    (∀ l, Under x (Fold.bot q₀+1) (Bottom.tip l) s (d l) (X l)) ∧
    W₀ = Core.View.enter (Fold.bot q₀) d b W X (Wharf.target i) W₀.shift n ∧
    W₁ = Core.View.exit c (Fold.bot q₀) W X W₁.shift ∧
    D₀.side = Core.View.externalArms E (Fold.bot q₀) d b (Wharf.addr i d Bottom.name) X ∧
    D₀.start = Flood.beforeAt x E (Fold.bot q₀) (R.hub k) W W₀.shift

/-- A pale response records how the extra pairs were adjoined. -/
def White (r : Profile a x job f) (q₀ : Fold.Slot x) (A : Matrix (Fin N) (Fin N) F)
    (pay : Fin m → ℤ) (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (W₀ W₁ : Chamber.Cell F N m) (u : Hearth.Bid F) :=
  let t := Slip.draft (Brine.job u.1.1.1)
  ∃ src, Nonempty (Batch.Shape W₀.data W₁.data t src) ∧
    Roll a x A job f pay s V (Fold.hub r.sound q₀)
      (Fold.bot q₀) W₀.data (Fold.top q₀) W₁.data ∧
    Filled a r.sound q₀ (Torch.pairs a q₀) t src ∧
    W₀.packet = (Batch.handle t).1 ∧ W₁.packet = (Batch.run t).1.1 ∧
    W₀.limit = Batch.base t ∧ W₁.limit = Batch.base t + Batch.width t

end NR15.Flag.Aux.Vessel

