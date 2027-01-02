import NR15.Flag.VesselSystem
import NR15.Flag.VesselOpened
import NR15.Flag.VesselWelcome
import NR15.Flag.VesselShore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

structure Atlas (δ : ℝ) (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f)
    (pay : Fin m → ℤ) (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (ξ σ τ : Mem ℕ) (code : Epoch.Codes)
    (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F)) (alt : Alt A)
    (R h S L J l clock₀ : ℕ) : Prop where
  stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q
  focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val
  means : Chamber.Means δ r.sound code.1 R h S L J l
  age : Ridge.Clock r.sound t₀ clock₀
  cal : Begins x A job f pay s V 0
  inc : Growing N x 0
  dye : Paint x s
  walk : Tide x A job f pay s V alt E 0
  broad : Bound.Broad N x
  high : m ≤ code.1
  bound : ∀ i : Fin N, Epoch.raw code i.val < 3*code.1
  inj : Function.Injective (fun i : Fin N => Epoch.raw code i.val)
  real : Torch.Actual r.sound E Ψ
  ok : NR15.Root.TF.Sound F C
  worth : ∀ r₁, Bottom.Worth r.sound r₁ (pick r₁)
  keys : ∀ i : Fin N, ξ i.val = Zone.physical code.1 i.val
  height : ∀ q, 6*(Ridge.finish r.sound q + 1) ≤ S*h

structure Supply (a : Fold.Panel F) (p : Level.Sound N x) (q : Fold.Slot x)
    (V : Publication F N (Fin m)) (s : Fin N → ℤ) (E : Pullback F N)
    (Ψ : ℕ → Dual F (Fin N → F)) (ξ : Mem ℕ) (Y₀ : Fin N → Fin N → F)
    (P Q : Mix.Reg F N) (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ)
    (z₀ : Mem Card) (Z : TagTree.Array) (cut : ℕ) (L₀ : Grid F) : Prop where
  outside : OutsideData p q V s E Y₀ Q code t₀ z₀ Z cut
  welcome : Welcome p q s Ψ ξ Y₀ P Q code z₀ L₀
  leaves : Identifies a Z m
  size : m ≤ cut
  clean : Ramp.Remote code.1 (rank p q) ξ Q

end NR15.Flag.Aux.Vessel
