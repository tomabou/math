import NR15.Exception.Slots
import NR15.Exception.ByRow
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


structure Profile (n d N H b Q : ℕ) [NeZero n] (η : Replace.Packet F) (m : Mem Bool)
    (w : Mem ℕ) (Z : Finset (Fin n)) (g : Fin n → Fin n) : Prop where
  width : n ≤ N
  rows : d ≤ n
  rank : H * H ≤ N
  height : d ≤ H * H
  length : η.1 ≤ H * H
  pos : 0 < b
  limit : b ≤ H
  tape : NR15.Root.Match.Straight n (rowBits n d) η
  marks : ∀ i : Fin n, m i.val = true ↔ i ∈ Z
  map : ∀ i : Fin n, w i.val = (g i).val
  cost : b * Z.card ≤ H * Q
  slots : ∀ i, (portion η g i).card ≤ 6*b
  nonempty : ∀ k < η.1, 0 < quantity Z g (g (Old.pin n η k))
  black : ∀ k < η.1, (owners g d (g (Old.pin n η k))).card ≤ b
  total : ∀ k < η.1, (owners g n (g (Old.pin n η k))).card * (H*H) ≤ 2*N*b
  equal : ∀ k < η.1, ∀ i, Old.delta n η k i ≠ 0 → g i = g (Old.pin n η k)
  sparse : ∃ bad : Finset ℕ, (∀ i, (bad.filter (fun j => g (Old.pin n η j) = i)).card ≤
      2000 * quantity Z g i ^ 3) ∧
    ∀ i, (remainder n η bad i).card ≤
      ((visits n η i η.1).card+1)*(quantity Z g (g i)*4)

theorem profile {s₁ : Mem Bool} {w : Mem ℕ}
    (y₀ : NR15.Exception.Ready n d N H b Q κ D p₀ μ s₁ m w)
    (e : Partition D (Reel.flagged κ μ) L) :
    ∃ m₁ Z g, Profile n d N H b Q (φ) m₁ w Z g := by
  obtain ⟨Z,g,_,h,c⟩ := y₀.cells
  let m₁ := fun j : ℕ => decide (∃ i ∈ Z, (i : Fin n).val = j)
  have f (i : Fin n) : m₁ i.val = true ↔ i ∈ Z := by simp [m₁,Fin.val_inj]
  obtain ⟨α,π,P,T,E,t,r⟩ := y₀.record
  obtain ⟨a,u,v⟩ := c.crowded
  have y : Frame n d N H b Q κ D p₀ μ Z g P L a :=
    ⟨y₀.raw,Spur.window t r,c,e,u,v⟩
  exact ⟨m₁,Z,g,y₀.width,y₀.rows,y₀.rank,y₀.height,e.le.trans y₀.splits,y₀.pos,y₀.limit,
    e.straight y₀.raw,f,h,c.budget,y.count_slots,fun _ => y.compact_marks,
    fun _ => y.black_size,fun _ => y.total_size,fun _ h₁ _ => y.compact_equal h₁,
    gaps L a,y.count_gaps,y.by_row⟩


end NR15.Exception
