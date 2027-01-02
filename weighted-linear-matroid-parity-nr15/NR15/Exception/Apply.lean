import NR15.Exception.Reduce
import NR15.Exception.SweepPay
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


def run (n d b : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (s m : Mem Bool) (w : Mem ℕ) (V : Grid F) :=
  Crew.sweep n d b (packed n κ D p s) m w V

variable {s₁ : Mem Bool} {w : Mem ℕ}

theorem moved (z : NR15.Exception.Ready n d N H b Q κ D p₀ μ s₁ m w)
    (u : NR15.Root.Match.Lined (rowBits n d) K Y) :
    NR15.Root.Match.Lined (rowBits n d) (transport (Spur.drive false (Shoal.charged κ μ)) K)
      (run n d b κ D p₀ s₁ m w Y) := by
  obtain ⟨m₁,_,_,p⟩ := profile z (trace z)
  rw [refine_charged z]
  exact Crew.moved (m:=m₁) p u

omit [NeZero n] in
theorem Valid.compiled (z : NR15.Exception.Valid n d N H b Q κ D p₀ s₁ m w) :
    ∃ m₁, Crew.compiled n d N H b Q (packed n κ D p₀ s₁) m₁ w := by
  obtain ⟨a,u,r⟩ := z
  obtain ⟨m₁,y⟩ := profile r (trace r)
  exact ⟨m₁,a,y⟩


end NR15.Exception
