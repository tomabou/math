import NR15.Exception.Amortized
import NR15.Exception.Execute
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


def whole (n d b : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (X : Grid F) :=
  ((n,d,b),κ,m,w,X)

theorem pay_sweep (d₁ : 0 < δ)
    (z : ∀ i, compiled (n₀ i) (d₀ i) (N₀ i) (H₀ i) (b₀ i) (Q₀ i) (f i) (m₀ i) (w₀ i))
    (x : ι → Grid F) (actual : ι → Mem Bool) :
    Paid F (fun i => whole (n₀ i) (d₀ i) (b₀ i) (f i) (actual i) (w₀ i) (x i))
      (fun i => sweep (n₀ i) (d₀ i) (b₀ i) (f i) (m₀ i) (w₀ i) (x i))
      (fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)) := by
  let T := fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)
  let J := fun i => whole (n₀ i) (d₀ i) (b₀ i) (f i) (actual i) (w₀ i) (x i)
  have b : Budget T := fun i => (z i).budget d₁.le
  have h := fun i => (z i).area d₁.le
  have u : Paid F J J T := Paid.input
  have n := u.fst.fst
  have d := u.fst.snd.fst
  have w := u.snd.fst.pair (((Fixed.bit false).empty.paid _ b).pair u.snd.snd.snd.fst)
  have r := u.fst.snd.snd
  have e := (((n.pair (r.pair (d.pair n))).pair w).pair u.snd.snd.snd.snd).seq
    (pay_execute (a₀:=d₀) (l₀:=n₀) d₁ z (fun _ => Or.inl ⟨rfl,rfl⟩) x)
  have m := Transmit.pay_mirror b n d e h
  have j := (((n.pair (r.pair (n.pair d))).pair w).pair m).seq
    (pay_execute (a₀:=n₀) (l₀:=d₀) d₁ z (fun _ => Or.inr ⟨rfl,rfl⟩) _)
  exact Transmit.pay_mirror b d n j (fun i => (h i).swap)


end NR15.Exception.Crew
