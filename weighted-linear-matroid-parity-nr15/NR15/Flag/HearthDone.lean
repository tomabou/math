import NR15.Flag.Hearth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k t K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

variable {a b : Cell F N m} {c d : Bool} {G : Grid F}
    {i : Fin N} {j : ℕ} {v : Fin N → F}
    {Ψ : ℕ → Dual F (Fin N → F)}

open Station.Menu
variable {l : ℕ} {e : Station.Stroke F N} {P : Page F} {W : Torch.Page F}
  {ξ : Mem ℕ} {T : Finset (Fin N)}
local notation "here₀" => (node x E a)
local notation "next₀" => (node x E b)
local notation "ids₀" => (Mix.applyIds ξ (Torch.seats W))
local notation "tests₀" => (Torch.audience q d)
local notation "arms₀" => (Zone.arms K (Ridge.rank p q))

variable {N₀ R : ℕ}
local notation "cap₀" => (S*h)
local notation "width₀" => (S*Ridge.rows p q false)
local notation "rate₀" => (Replay.instant δ cap₀ L width₀)
local notation "job₀" => (atStage e P b W ξ q d cap₀ l)



variable {Z Z₁ : TagTree.Array} {u : Hearth.Seal F}
open Hearth

def issued (e : Station.Stroke F N) (P : Page F) (b : Cell F N m) (Z : TagTree.Array) :
    Hearth.Effect F := (action e P b,Z,b.shift,b.limit)

def trace (x : Cabinet F) (q : Fold.Slot x) (d : Bool)
    (e : Station.Stroke F N) (P : Page F) (b : Cell F N m) (Z : TagTree.Array)
    (W : Torch.Page F) (ξ : Mem ℕ) (G : Grid F) (cap l : ℕ) : Hearth.Seal F :=
  (issued e P b Z, applyStage (atStage e P b W ξ q d cap l,G))

structure Done (s : Fin N → ℤ) (uid : Fin N → ℕ) (E : Pullback F N)
    (Y : Publication F N (Fin m)) (τ : Reprice.Task U N) (f : Fin m → U)
    (p : Level.Sound N x) (q : Fold.Slot x) (K J l : ℕ)
    (a b : Cell F N m) (e : Station.Stroke F N) (P : Page F)
    (Z : TagTree.Array) (k : ℕ) (Ψ : ℕ → Dual F (Fin N → F))
    (d : Bool) (u : Hearth.Seal F) : Prop
    extends Stage s uid E Y τ f p q K J l a b e P where
  stores : Bundle.Resides b.data b.packet Fin.val u.1.2.1 b.limit k
  tags : TagTree.Agrees Z u.1.2.1 a.limit
  blank : TF.Blank b.packet
  writes : u.1 = issued e P b u.1.2.1
  emits : Chamber.emits x E s uid p Ψ q d u.2 b

variable (z : Price p R h S L K J l)
    (g : Stage s uid E Y τ f p q K J l a b e P)
    (y : Seats p q b W)
    (ka : ∀ i : Fin N, ξ i.val = uid i)
    (inj : Function.Injective uid)
    (outside : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (walk : Tide x A τ f pay s Y alt E 0)
    (paint : Paint x s)
include z g y ka inj outside walk paint
theorem Stage.done
    (before : ∀ i v, Station.direct s uid e.start (node x E a) false i v →
      Torch.Hears p Ψ q d G i v)
    (side : ∀ i v, e.side false i v → Torch.Hears p Ψ q d G i v)
    (store : Bundle.Resides b.data b.packet Fin.val Z₁ b.limit k)
    (keep : TagTree.Agrees Z Z₁ a.limit)
    (clear : TF.Blank b.packet) :
    Done s uid E Y τ f p q K J l a b e P Z k Ψ d
      (trace x q d e P b Z₁ W ξ G cap₀ l) :=
  ⟨g,store,keep,clear,rfl,g.emit y ka inj outside walk z paint before side⟩

end NR15.Flag.Aux.Chamber
