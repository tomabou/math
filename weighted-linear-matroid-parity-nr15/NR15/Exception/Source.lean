import NR15.Exception.Divided
import NR15.Exception.Clock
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


structure Origin (n : ℕ) [NeZero n] (κ : Replace.Packet F) (μ : Fin n → Prop)
    (L : Layers) (p : Mem ℕ) (bad : Finset ℕ) (i : Fin n) (k : ℕ) : Prop where
  bound : k < L.1
  lo : start L k ≤ address n L p k i.val
  hi : address n L p k i.val ≤ stop L k
  time : address n L p k i.val < κ.1
  good : address n L p k i.val ∉ bad
  hit : Reel.flagged κ μ (address n L p k i.val)
  active : Old.delta n κ (address n L p k i.val) i ≠ 0
  inside : i ∈ Old.area n κ (address n L p k i.val)
  other : Old.pin n (compact n κ L p) k ≠ i

variable (h : Raw n χ κ D p₀) (z : Partition D (Reel.flagged κ μ) L)
include h z

theorem origin (a : k ∈ remainder n (φ) (gaps L bad) i) : Origin n κ μ L p₀ bad i k := by
  obtain ⟨q₁,u⟩ := mem_filter.mp a
  obtain ⟨q₂,e⟩ := mem_sdiff.mp q₁
  have p : k < L.1 := mem_range.mp q₂
  obtain ⟨lo,hi,w⟩ := z.present h p u
  have d := hi.trans_lt (z.bound h p)
  have v := ne_of_eq_of_ne w u
  refine ⟨p,lo,hi,d,?_,((z.exact _ p _).mp ⟨lo,hi⟩).2.2,v,(h.proper d).inside i v,?_⟩
  · exact fun e₀ => e (mem_filter.mpr ⟨q₂,_,e₀,lo,hi⟩)
  · exact fun y => u (y ▸ (z.proper h p).diag)

namespace Origin
variable (u₀ : Origin n κ μ L p₀ bad i k) (u₁ : Origin n κ μ L p₀ bad i l)
include u₀ u₁

theorem earlier (r : k < l) : loc k i.val < loc l i.val :=
  (u₀.hi.trans_lt (z.ordered h r u₁.bound)).trans_le u₁.lo

theorem inject (r : loc k i.val = loc l i.val) : k = l := by
  rcases lt_trichotomy k l with q|q|q
  · exact ((earlier h z u₀ u₁ q).ne r).elim
  · exact q
  exact ((earlier h z u₁ u₀ q).ne r.symm).elim

end Origin


end NR15.Exception
