import NR15.Flag.ChamberStage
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
variable (g : Stage s uid E Y τ f p q K J l a b e P)
    (y : Seats p q b W)
    (ka : ∀ i : Fin N, ξ i.val = uid i)
    (inj : Function.Injective uid)
    (outside : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (walk : Tide x A τ f pay s Y alt E 0)

structure Price (p : Level.Sound N x) (R h S L K J l : ℕ) : Prop where
  scale : Cloth.Scale K R h S L
  dims : N ≤ K
  depth : 0 < h
  level : 36*J+12 ≤ S
  tests : l+1 ≤ L
  audience : ∀ q d, (Torch.audience (x:=x) q d).1 ≤ S*h

variable (z : Price p R h S L K J l) (paint : Paint x s)

include g y z paint
theorem Stage.limits :
    Sample.Bounds here₀ e next₀ P ids₀ tests₀ cap₀ l width₀ L := by
  obtain ⟨T,u,t⟩ := y.pages
  have r : T ⊆ Fold.Body p q := by
    intro i w
    exact g.localize (t ▸ show i ∈ (↑T : Set (Fin N)) from w)
  have s : T.Nonempty := ⟨b.pivot,show b.pivot ∈ (↑T : Set (Fin N)) by
    rw [t];exact g.result.inside.resident⟩
  refine Sample.rate z.scale g.cost u z.level z.dims z.depth z.tests s r ?_
    ((Nat.le_succ _).trans (g.result.size g.localize)) (z.audience q d)
  apply g.start.pool paint _ false
  refine g.step.nested.1.trans ?_
  rw [g.step.phase.dom]
  exact g.localize

include ka inj outside walk
theorem Stage.fee (v : 0 < δ) :
    Sample.successful δ rate₀ (docket job₀,G) :=
  (g.valid y ka inj outside walk).paid (g.limits y z paint) v
    (Torch.simple (Fold.book x,q.val,d))

theorem Stage.emit
    (before : ∀ i v, Station.direct s uid e.start (node x E a) false i v →
      Torch.Hears p Ψ q d G i v)
    (side : ∀ i v, e.side false i v → Torch.Hears p Ψ q d G i v) :
    emits x E s uid p Ψ q d (applyStage (job₀,G)) b :=
  (g.valid y ka inj outside walk).emit (g.limits y z paint) before side

end NR15.Flag.Aux.Chamber
