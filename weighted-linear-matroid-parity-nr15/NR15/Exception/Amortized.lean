import NR15.Exception.StageCost
import NR15.Exception.Account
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


def compiled (n d N H b Q : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) :=
  ∃ (_ : NeZero n), ∃ Z g, Profile n d N H b Q κ m w Z g

omit [NeZero n] in
theorem compiled.area (e : compiled n d N H b Q κ m w) (d₁ : 0 ≤ δ) :
    Transmit.Area n d (Spur.price δ N H Q) := by
  obtain ⟨_,_,_,p⟩ := e
  exact Crew.area p d₁

omit [NeZero n] in
theorem compiled.fits (e : compiled n d N H b Q κ m w) (u₀ : Mode n d a l) :
    Fits n d N H b Q a l κ m w := by
  obtain ⟨x,Z,g,p⟩ := e
  exact ⟨x,Z,g,p,u₀⟩

omit [NeZero n] in
theorem compiled.budget (e : compiled n d N H b Q κ m w) (d₁ : 0 ≤ δ) :
    1 ≤ Spur.price δ N H Q := by
  obtain ⟨x,_,_,p⟩ := e
  exact (Nat.one_le_cast.mpr (NeZero.pos n)).trans (Crew.area p d₁).m₀

theorem pay_execute (d₁ : 0 < δ)
    (z : ∀ i, compiled (n₀ i) (d₀ i) (N₀ i) (H₀ i) (b₀ i) (Q₀ i) (f i) (m₀ i) (w₀ i))
    (q : ∀ i, Mode (n₀ i) (d₀ i) (a₀ i) (l₀ i)) (x : ι → Grid F) :
    Paid F (fun i => (prep (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i),x i))
      (fun i => execute (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (x i))
      (fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)) := by
  let T := fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)
  let U := fun i => charge δ (N₀ i) (H₀ i) (b₀ i) (n₀ i) (f i) (m₀ i) (w₀ i)
  let W := fun i => stream (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (x i)
  let c := fun i => (f i).1
  have b : Budget T := fun i => (z i).budget d₁.le
  have r := fun i => (z i).fits (q i)
  have u (i) (j) (_ : j < c i) : 1 ≤ U i j := (r i).pos _ _
  refine Paid.amortized (n:=c) (s:=W) b u 1 ?_ Paid.input.fst.snd.fst.fst Paid.input.snd ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    obtain ⟨_,_,_,p⟩ := z i
    exact spent p d₁.le
  exact ((Paid.input.fst.fst.fst.pair Paid.input.fst.snd).pair Paid.input.snd).seq
    (pay_stage d₁ (fun j : Tick c => r j.1) (fun j => j.2.isLt) (fun j => W j.1 j.2.val))


end NR15.Exception.Crew
