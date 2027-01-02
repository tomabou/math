import NR15.Flag.ChamberCost
import NR15.Flag.ChamberInvoice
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

variable (z : Price p R h S L K J l) (paint : Paint x s)
include g y z paint ka inj outside walk in
theorem Stage.ok (v : 0 < δ) :
    Chamber.ok δ rate₀ (job₀,G) := by
  refine ⟨?_,g.fee y ka inj outside walk z paint v⟩
  have t : Sample.Bounds here₀ e next₀ P ids₀ tests₀ cap₀ l width₀ L := g.limits y z paint
  have k : 0 < cap₀ := (by decide : 0 < 12).trans_le t.height
  refine Replay.fee_ge v k ((Nat.zero_lt_succ _).trans_le z.tests) ?_
  refine Nat.le_trans (m:=width₀) ?_ ((Nat.le_mul_of_pos_right _ k).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
  exact (Nat.le_add_right ids₀.1 3).trans t.amount

end NR15.Flag.Aux.Chamber
