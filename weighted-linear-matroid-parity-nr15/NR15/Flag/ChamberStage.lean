import NR15.Flag.ChamberContent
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

structure Stage (s : Fin N → ℤ) (uid : Fin N → ℕ) (E : Pullback F N)
    (Y : Publication F N (Fin m)) (τ : Reprice.Task U N) (f : Fin m → U)
    (p : Level.Sound N x) (q : Fold.Slot x) (K J l : ℕ)
    (a b : Cell F N m) (e : Station.Stroke F N) (P : Page F) : Prop where
  step : Station.Step s uid (node x E a) e (node x E b)
  safe : Station.Safe K (Ridge.rank p q) (node x E a) e (node x E b)
  old : Crossing.support a.packet false ⊆ Zone.arms K (Ridge.rank p q)
  offer : Offers s uid (node x E a) e P
  cost : Cloth.Costed p q J e P
  demand : e.demand ≤ l
  start : Live x Y s a
  result : Live x Y s b
  post : Pulse.Face.Safe x Y τ f (face a) (face b) e.entry.1
  localize : Level.cell x b.level b.pivot ⊆ ↑(Fold.Body p q)

abbrev Output (F : Type) := Sluice.Entry F × Page F × Bundle.Packet
def action (e : Station.Stroke F N) (P : Page F) (b : Cell F N m) : Output F :=
  (e.entry,P,b.packet)

abbrev Request (F : Type) := (Output F × Torch.Page F × Mem ℕ) × Ids × ℕ × ℕ
def docket (w : Request F) : Sample.Docket F :=
  (w.1.1,(Mix.applyIds w.1.2.2 (Torch.seats w.1.2.1),w.2.1),w.2.2)

def applyStage (v : Request F × Grid F) := Sample.run (docket v.1,v.2)

def atStage (e : Station.Stroke F N) (P : Page F) (b : Cell F N m)
    (W : Torch.Page F) (ξ : Mem ℕ) (q : Fold.Slot x) (d : Bool) (h l : ℕ) :
    Request F := ((action e P b,W,ξ),Torch.audience q d,h,l)

structure Seats (p : Level.Sound N x) (q : Fold.Slot x)
    (b : Cell F N m) (W : Torch.Page F) : Prop where
  pages : ∃ T : Finset (Fin N), Fold.Names (Torch.seats W) T ∧
    (↑T : Set (Fin N)) = Level.cell x b.level b.pivot

variable (g : Stage s uid E Y τ f p q K J l a b e P)
    (y : Seats p q b W)
    (ka : ∀ i : Fin N, ξ i.val = uid i)
    (inj : Function.Injective uid)
    (outside : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (walk : Tide x A τ f pay s Y alt E 0)
include y ka inj in
theorem Seats.listed :
    Beam.Lists uid s false (node x E b).chart.dom ids₀ := by
  obtain ⟨T,u,e⟩ := y.pages
  change Beam.Lists _ _ _ (Level.cell x b.level b.pivot) _
  rw [← e]
  exact Sample.listed u inj (fun _ _ => ka _)

include g y ka inj outside walk in
theorem Stage.valid : Sample.Valid s uid K (Ridge.rank p q) here₀ e next₀ P l ids₀ :=
  ⟨g.start.ready walk p,g.step,g.old,g.safe,outside,g.offer,y.listed ka inj,g.demand⟩

end NR15.Flag.Aux.Chamber
