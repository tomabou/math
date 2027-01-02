import NR15.Flag.VesselLand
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

open NR53.Packing NR53.Branched.Rescan.Period
variable {alt : Alt A}
    {C₁ : Ledger F N (Fin m)}
    (walk : Tide x A job f pay s V alt E 0)
    (broad : Bound.Broad N x)
    (dye : Paint x s) (leaves : Identifies a Z m) (room : max N m ≤ n)
    (raw : ∀ c (i : Fin N), Beam.want s c i → Q c (Epoch.raw code i.val) (axis F i))

include r₀ walk broad dye leaves room raw
theorem tiny_dock (v : Dyad a x s i a₀ C₁)
    (cell : AtCell x V s i a₀ C₁)
    (narrow : ¬IndexStack.wide a₀ (Level.cell x i a₀))
    (lines : ∀ j ∈ Level.cell x i a₀, Y₀ j = axis F j) :
    ∃ W₁, Docked x V s i a₀ (tiny a i a₀.val) Z n 0 W₁ E Y₀ Q
      (Epoch.raw code ∘ (tiny a i a₀.val).2) := by
  obtain ⟨θ,t,_⟩ := Dyad.concrete dye leaves room v cell r₀.same
  obtain ⟨j,l,w,_,b,_,rfl⟩ := v
  let d := Ledger.initial F (wageOn N x i) s l j
  have u := (Physical.axis x s i a₀).under cell
  have eq : Wedge.extend (axis F) ∘ d.column = d.column :=
    funext fun w => Hubs.columns (d.column w)
  change Under _ _ _ _ d _ at u
  rw [eq] at u
  refine ⟨⟨i,a₀,axis F,d,d.column,(tiny a i a₀.val).1,0,n⟩,
    ⟨rfl,rfl,Physical.axis _ _ _ _,u,θ,t⟩,?_,?_⟩
  · exact fun k h => (Tide.fixed r₀.sound broad walk h narrow).trans (lines k h).symm
  intro e c h
  change Q c (Epoch.raw code (Fold.Panel.peer a a₀.val)) (E i (axis F j))
  rw [w,Tide.fixed r₀.sound broad walk b narrow]
  exact raw _ _ h

end NR15.Flag.Aux.Vessel
