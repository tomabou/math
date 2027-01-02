import NR15.Flag.VesselArchive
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

/-- A single published stage. Launch and charging are separate because
preserved stages will be replayed without a contact oracle. -/
structure Printed (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q₀ : Fold.Slot x) (d : Bool) (W₀ W₁ : Chamber.Cell F N m)
    (D : Station.Stroke F N) (B : TagTree.Array) (n J l : ℕ)
    (old : Station.Stroke F N) (P : Mix.Reg F N) (u : Gift F) : Prop where
  written : Saved C A r pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B u.1.1.2.1 (note u.2 n)
  result : Coffer r.sound code.1 t₀ s ξ E V Ψ q₀ d W₁ D u.1.1.2.1 u.1.2
  issued : ∃ p k, Chamber.Done s (fun i => ξ i.val) E V job f r.sound q₀ code.1 J l W₀ W₁ D p B k Ψ d u.1
  chain : 0 < n → Station.Joined (Chamber.node x E W₀) old D
  opened : Foam.Adds s ξ (Chamber.node x E W₀).chart.dom D P

variable {v₁ : Station.Stroke F N}
    (ok : Chamber.Done s (fun i => ξ i.val) E V job f p q₀ code.1 J l W₀ W₁
      D page B k Ψ d u.1)
    (shell : Coffer p code.1 t₀ s ξ E V Ψ q₀ d W₁ D u.1.1.2.1 u.1.2)
include r₀ g ok shell
theorem printed
    (seen : stored C A r₀ pay s V ξ code t₀ pick q₀ d W₀ W₁ B u.1.1.2.1 (note u.2 n) D E)
    (point : W₀.pivot = Ramp.placeIn p pick q₀ d)
    (level : W₀.level = Ramp.placeLevel q₀ d)
    (top : d = false → W₀.limit = Zone.openAt code.1 (address code.1 p t₀ q₀))
    (link : 0 < n → Station.Joined (Chamber.node x E W₀) v₁ D)
    (entry₀ : Foam.Adds s ξ (Chamber.node x E W₀).chart.dom D P) :
    Printed C A r₀ pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l v₁ P u :=
  ⟨archive r₀ g ok shell seen point level top,shell,⟨_,_,ok⟩,link,entry₀⟩

end NR15.Flag.Aux.Vessel


