import NR15.Exception.GridPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


def dispatch (b _k l : ℕ) (κ : Replace.Packet F) (R D : Directory) (X : Grid F) :=
  ((b,0,l),κ,(R,D),X)

theorem pay_rewrite (d₁ : 0 < δ)
    (z : ∀ i, Kernel.Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (count (R₀ i)) (l₀ i) (count (D₀ i)))
    (e : ∀ i, Kernel.Few (k₀ i) (count (R₀ i)) (count (D₀ i)) (coeff (f i) (R₀ i) (D₀ i)))
    (x : ι → Grid F) :
    Paid F (fun i => dispatch (b₀ i) (k₀ i) (l₀ i) (f i) (R₀ i) (D₀ i) (x i))
      (fun i => rewriteRows (b₀ i) (k₀ i) (l₀ i) (f i) (R₀ i) (D₀ i) (x i))
      (fun i => Kernel.bill δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) := by
  apply Kernel.release
  let T := fun i => Kernel.fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)
  have b : Budget T := fun i => (z i).big d₁.le
  let J := fun i => dispatch (b₀ i) (k₀ i) (l₀ i) (f i) (R₀ i) (D₀ i) (x i)
  have u : Paid F J J T := Paid.input
  have r := u.snd.snd.fst.fst
  have p := u.snd.snd.fst.snd
  have X := u.snd.snd.snd
  have l := u.fst.snd.snd
  have h (i) : (Kernel.work (count (R₀ i)) (count (D₀ i)):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (z i).allocated).trans ((z i).raw d₁.le)
  have y := pay_coeff b u.snd.fst r p h
  have g := pay_pivots b u.snd.fst r p h
  have w := pay_block b l r X (fun i =>
    (Nat.cast_le.mpr (z i).output).trans ((z i).raw d₁.le))
  have v := ((u.fst.fst.pair u.fst.snd.fst).pair ((r.fst.fst.fst.pair
    (l.pair p.fst.fst.fst)).pair (g.pair (y.pair w)))).seq
      ((Kernel.pay_adapt d₁ z e _ _).mono (U:=T) (fun i => by
        refine le_mul_of_one_le_left (by unfold Kernel.bill; positivity) ?_
        unfold Kernel.rate
        linarith [Kernel.fee_pos δ]))
  exact pay_scatter b r X v (fun i => (Kernel.rect_cost (h i)).1)


end NR15.Exception.Crew
