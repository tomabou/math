import NR15.Flag.Hearth
import NR15.Flag.ClothCharge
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

def due (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) :=
  Replay.fee δ (S*h) L (4*S*S*Ridge.labour K R h p q)

structure Means (δ : ℝ) (p : Level.Sound N x) (K R h S L J l : ℕ) : Prop
    extends Price p R h S L K J l where
  power : 0 < δ
  dark : Level.count x ≤ R
  work : NR15.Root.TF.scale K+6 ≤ J
  log : Nat.log 2 N ≤ l

local notation "base₁" => (Ridge.labour K R h p q)
local notation "due₀" => (due δ K R h S L p q)
variable (z : Means δ p K R h S L J l)
include z

theorem Means.top : 0 < cap₀ := Nat.mul_pos z.scale.pos z.depth
theorem Means.len : 0 < L := (Nat.zero_lt_succ _).trans_le z.tests

theorem Means.gross : rate₀ ≤ due₀ := by
  unfold Replay.instant due Replay.fee
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  rw [show 4*(width₀*cap₀) = 4*S*S*(h*Ridge.rows p q false) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem Means.one (q : Fold.Slot x) :
    1 ≤ Replay.instant δ cap₀ L (S*Ridge.rows p q false) := by
  rw [← Nat.cast_one (R:=ℝ)]
  exact Replay.fee_ge z.power z.top z.len
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos z.scale.pos (Ridge.rows_pos p q false)) z.top))

theorem Means.nat (u : n ≤ S*base₁) : (n:ℝ) ≤ due₀ := by
  apply Replay.fee_ge z.power z.top z.len
  exact u.trans (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ z.scale.pos)))

theorem Means.budget : 1 ≤ due₀ := (z.one q).trans (z.gross (q:=q))

theorem Means.rows : (Ridge.rows p q false:ℝ) ≤ due₀ :=
  z.nat (q:=q) ((Ridge.cells_paid (N:=K) (R:=R) z.depth p q).trans (Nat.le_mul_of_pos_left _ z.scale.pos))

theorem Means.black {y u : ℕ} (a : y ≤ 2*base₁)
    (b : u ≤ Ridge.rows p q false) (g : n ≤ NR15.Root.TF.scale K) :
    ((3*(y*n)+u:ℕ):ℝ) ≤ due₀ := by
  have h := z.work
  have k := z.level
  have v := b.trans (Ridge.cells_paid (N:=K) (R:=R) z.depth p q)
  apply z.nat
  calc
    _ ≤ 3*(2*base₁*n)+base₁ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)) v
    _ = (6*n+1)*base₁ := by ring
    _ ≤ S*base₁ := Nat.mul_le_mul_right _ (by omega)

theorem Means.pale {y : ℕ} (a : y ≤ 12*base₁) : (y:ℝ) ≤ due₀ :=
  z.nat (a.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans z.level)))

theorem Means.outside (w : ∀ i : Fin N, ξ i.val = Zone.physical K i.val) (i : Fin N) :
    ξ i.val ∉ arms₀ := by
  rw [w]; exact Zone.physical_safe (i.isLt.trans_le z.dims)

theorem Means.injective (w : ∀ i : Fin N, ξ i.val = Zone.physical K i.val) :
    Function.Injective (fun i : Fin N => ξ i.val) := by
  intro i j r
  exact Fin.ext (Nat.add_left_cancel ((w i).symm.trans (r.trans (w j))))

end NR15.Flag.Aux.Chamber
