import NR15.Exception.Apply
import NR15.Exception.Payment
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


abbrev Pack (F : Type) := ℕ × (Replace.Packet F × Postorder.Split.Table × Mem ℕ) × Mem Bool

variable (d₁ : 0 < δ) (z : ∀ i, NR15.Exception.Valid (n₀ i) (d₀ i) (N₀ i) (H₀ i) (b₀ i) (Q₀ i)
    (f i) (D₀ i) (p₁ i) (s₀ i) (m₀ i) (w₀ i))
include d₁ z

theorem pay_packed :
    Paid F (fun i => (n₀ i,(f i,D₀ i,p₁ i),s₀ i))
      (fun i => packed (n₀ i) (f i) (D₀ i) (p₁ i) (s₀ i))
      (fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)) := by
  let T := fun i => Spur.price δ (N₀ i) (H₀ i) (Q₀ i)
  let J := fun i => (n₀ i,(f i,D₀ i,p₁ i),s₀ i)
  have b : Budget T := fun i => (z i).budget d₁.le
  have u : Paid F J J T := Paid.input
  have q : Fixed F (fun y : Pack F => scaleAt y.1 y.2.1.1 y.2.2 y.2.1.2.1
      (NR15.Root.Slice.sort 1 0 0)) := by
    unfold scaleAt NR15.Root.Slice.sort
    circuit
  have a (i) : ((D₀ i).1:ℝ)*NR15.Root.Slice.rate (N₀ i) ≤ T i := by
    rw [NR15.Root.Slice.rate,mul_comm (Spur.base _)]
    exact (z i).rows d₁.le
  have m := (q.paid J b).seq (paid_tags _ N₀ (fun i => (z i).bounds.2.2.1)
    (fun i => (z i).bounds.2.2.2.1) (fun i => (z i).bounds.2.2.2.2.2)
    (fun i => (base_le _).trans ((z i).scale d₁.le)) a)
  exact (u.fst.pair (u.snd.fst.pair m)).seq (paid_compressed _ b
    (fun i => ((z i).tally d₁.le).1) (fun i => ((z i).tally d₁.le).2))


end NR15.Exception
