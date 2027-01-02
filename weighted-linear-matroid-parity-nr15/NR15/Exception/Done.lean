import NR15.Exception.PackPay
import NR15.Exception.Solver
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ

open NR53.Skew NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Hull NR15.Root.Slice NR15.Flag.RT
variable {χ : Fin n → Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {L : Layers} {η : Replace.Packet F} {P : Fin n → ℤ} {v x y : ℕ}
local notation "tip" => Old.pin n κ
local notation "zone" => Old.area n κ
local notation "lo₀" => start L
local notation "hi₀" => stop L
local notation "φ" => compact n κ L p₀
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "loc" => address n L p₀
local notation "Δ" => Old.delta n (compact n κ L p₀)

variable {δ : ℝ} {n₀ d₀ N₀ H₀ Q₀ b₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ s₀ : ι → Mem Bool} {w₀ p₁ : ι → Mem ℕ}
  {D₀ : ι → Postorder.Split.Table}


theorem paid (d₁ : 0 < δ) (z : ∀ i, NR15.Exception.Valid (n₀ i) (d₀ i) (N₀ i) (H₀ i)
    (b₀ i) (Q₀ i) (f i) (D₀ i) (p₁ i) (s₀ i) (m₀ i) (w₀ i)) (X : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (d₀ i) (b₀ i) (f i) (D₀ i) (p₁ i)
        (s₀ i) (m₀ i) (w₀ i) (X i))
      (fun i => run (n₀ i) (d₀ i) (b₀ i) (f i) (D₀ i) (p₁ i) (s₀ i) (m₀ i) (w₀ i) (X i))
      (fun i => NR15.Hull.price δ (N₀ i) (H₀ i) (Q₀ i)) := by
  let T := fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)
  let J := fun i => request (n₀ i) (d₀ i) (b₀ i) (f i) (D₀ i) (p₁ i)
        (s₀ i) (m₀ i) (w₀ i) (X i)
  have u : Paid F J J T := Paid.input
  have p := (u.fst.fst.pair (u.snd.fst.pair u.snd.snd.fst)).seq (pay_packed d₁ z)
  exact ((u.fst.pair (p.pair u.snd.snd.snd)).seq (Crew.pay_sweep (m₀:=fun i => (z i).compiled.choose) d₁
    (fun i => (z i).compiled.choose_spec) X m₀)).mono (fun i => (z i).whole d₁.le)

universe u₀

/-- All data in the density test and the correction are obtained from numeric inputs. -/
def solution (F : Type) [Field F] [DecidableEq F] : Solver.{u₀} F :=
  ⟨run, moved, paid⟩


end NR15.Exception
