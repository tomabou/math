import NR15.Exception.Ready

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


universe u₀

structure Solver (F : Type) [Field F] [DecidableEq F] where
  run : ℕ → ℕ → ℕ → Replace.Packet F → Postorder.Split.Table →
    Mem ℕ → Mem Bool → Mem Bool → Mem ℕ → Grid F → Grid F
  moved : ∀ {n d N H b Q : ℕ} [NeZero n] {κ : Replace.Packet F}
    {D : Postorder.Split.Table} {p : Mem ℕ} {μ : Fin n → Prop} {s m : Mem Bool}
    {w : Mem ℕ} {K : Matrix (Fin n) (Fin n) F} {V : Grid F},
    NR15.Exception.Ready n d N H b Q κ D p μ s m w →
    NR15.Root.Match.Lined (rowBits n d) K V →
    NR15.Root.Match.Lined (rowBits n d)
      (transport (Spur.drive false (Shoal.charged κ μ)) K) (run n d b κ D p s m w V)
  paid : ∀ {I : Type u₀} {δ : ℝ} {n d N H b Q : I → ℕ} {κ : I → Replace.Packet F}
    {D : I → Postorder.Split.Table} {p : I → Mem ℕ} {s m : I → Mem Bool} {w : I → Mem ℕ},
    0 < δ →
    (∀ i, NR15.Exception.Valid (n i) (d i) (N i) (H i) (b i) (Q i) (κ i) (D i) (p i)
        (s i) (m i) (w i)) → ∀ V : I → Grid F,
    Paid F (fun i => request (n i) (d i) (b i) (κ i) (D i) (p i) (s i) (m i) (w i) (V i))
      (fun i => run (n i) (d i) (b i) (κ i) (D i) (p i) (s i) (m i) (w i) (V i))
      (fun i => NR15.Hull.price δ (N i) (H i) (Q i))


end NR15.Exception
