import NR15.Exception.WritePay
import NR15.Exception.Terms
import NR15.Exception.Collect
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


abbrev Input (F : Type) := (ℕ × ℕ × ℕ × ℕ) × Replace.Packet F × Mem Bool × Mem ℕ

def prep (n b a l : ℕ) (κ : Replace.Packet F) (_m : Mem Bool) (w : Mem ℕ) : Input F :=
  ((n,b,a,l),κ,(fun _ => false),w)

def send (n b a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (t : ℕ) (X : Grid F) :=
  ((prep n b a l κ m w,t),X)

theorem pay_section (d₁ : 0 < δ)
    (z : ∀ i, Fits (n₀ i) (d₀ i) (N₀ i) (H₀ i) (b₀ i) (Q₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i))
    (t : ∀ i, t₀ i < (f i).1) (x : ι → Grid F) (b : Budget S)
    (h : ∀ i, (N₀ i:ℝ) ≤ S i)
    (e : ∀ i, Kernel.bill δ (N₀ i) (H₀ i) (b₀ i) (paidMarks (n₀ i) (f i) (m₀ i) (w₀ i) (t₀ i)) ≤ S i) :
    Paid F (fun i => send (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (t₀ i) (x i))
      (fun i => sectionAt (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i)
        (group (f i) (w₀ i) (t₀ i)) (x i)) S := by
  let J := fun i => send (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (t₀ i) (x i)
  have r : Paid F J J S := Paid.input
  have u := r.fst.fst.fst
  have κ := r.fst.fst.snd.fst
  have w := r.fst.fst.snd.snd.snd
  have g : Fixed F (fun v : Input F × ℕ => group v.1.2.1 v.1.2.2.2 v.2) := by
    unfold group Spur.point
    circuit
  have v := r.fst.thenFixed g b
  have a := u.snd.snd.fst
  have R := pay_axis b a (fun i => (Nat.cast_le.mpr (z i).limits.2.2.1).trans (h i)) w v
  have D := pay_times b a κ (fun i => (Nat.cast_le.mpr (z i).limits.2.2.2.1).trans (h i)) w v
  exact ((u.snd.fst.pair (((Fixed.num 0).paid _ b).pair u.snd.snd.snd)).pair
    (κ.pair ((R.pair D).pair r.snd))).seq
    ((pay_rewrite d₁ (fun i => ((z i).facts (t i)).1)
      (fun i => ((z i).facts (t i)).2) x).mono e)


end NR15.Exception.Crew
