import NR15.Flag.VesselCoffer
import NR15.Flag.TideBroad
import NR15.Flag.EntryTiny
import NR15.Flag.FloodLift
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

variable {r₁' : Card}
    {W₂ : Chamber.Cell F N m}
    {a₀ b₀ : Fin N}
    {i₀ : Mem ℕ}

/-- Information needed on a child independently of whether it
continues the current chain. -/
structure Landed (x : Cabinet F) (V : Publication F N (Fin m))
    (s : Fin N → ℤ) (g : ℕ) (i : Fin N) (v : Card)
    (Z : TagTree.Array) (n k : ℕ) (W : Chamber.Cell F N m) : Prop where
  pin : W.pivot = i
  lev : W.level = g
  physical : Physical x s g i W.physical
  under : Under x g i s W.data W.value
  card : ∃ θ, Manifest x V s g i W.data v Z n k θ

/-- Lifted rows already in the ambient table, with access to
the arm of the child by its stable address. -/
structure Docked (x : Cabinet F) (V : Publication F N (Fin m))
    (s : Fin N → ℤ) (g : ℕ) (i : Fin N) (v : Card)
    (Z : TagTree.Array) (n k : ℕ) (W : Chamber.Cell F N m)
    (E : Pullback F N) (Y₀ : Fin N → Fin N → F)
    (Q : Mix.Reg F N) (i₀ : Mem ℕ) : Prop extends Landed x V s g i v Z n k W where
  rows : ∀ j ∈ Level.cell x g i, E g (W.physical j) = Y₀ j
  arms : ∀ (j : Fin W.data.n) c, c = false ∨ W.data.tint j = 1 →
      Q c (i₀ j.val) (E g (W.value j))

variable (u₁ : Landed x V s n a₀ r₁' Z i j W₀)
    (v₁ : Docked x V s n a₀ r₁' Z i j W₀ E Y₀ Q i₀)
include u₁ in
theorem Landed.grow (e : TagTree.Agrees Z B i) (h : i ≤ k) :
    Landed x V s n a₀ r₁' B k j W₀ := by
  obtain ⟨θ,h₀⟩ := u₁.card
  exact {u₁ with card := ⟨θ,h₀.grow e h le_rfl⟩}

include v₁ in
theorem Docked.grow (e : TagTree.Agrees Z B i) (h : i ≤ k) :
    Docked x V s n a₀ r₁' B k j W₀ E Y₀ Q i₀ :=
  ⟨v₁.toLanded.grow e h,v₁.rows,v₁.arms⟩

variable (cof : Coffer p K t₀ s ξ E V Ψ q₀ d W₀ D B L₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)

include r₀ cof cal inc dye in
theorem landing (e : d = late q₀) :
    Landed x V s (Fold.top q₀) (Fold.hub p q₀) (Chamber.card ((a,q₀.val),W₀.packet))
      B (Zone.endAt K (address K p t₀ q₀)) (Bottom.limit p q₀) W₀ := by
  have lev := cof.level.trans (by rw [e,Ramp.Rim.last_lev p q₀] : _ = Fold.top q₀)
  refine ⟨cof.axis,lev,?_,?_,cof.carded r₀ cal inc dye e⟩
  · rw [← cof.axis,← lev]; exact cof.ready.physical
  rw [← cof.axis,← lev]; exact cof.ready.under

end NR15.Flag.Aux.Vessel
