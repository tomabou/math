import NR15.Exception.Four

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


namespace Frame
variable (y₀ : Frame n d N H b Q κ D p₀ μ Z g P L bad)
  {C : Finset ℕ}
include y₀

theorem by_visit (i : Fin n) (hc : ∀ k ∈ C, Origin n κ μ L p₀ bad i k)
    (hv : ∀ k ∈ C, (visits n (φ) i k).card = v) : C.card ≤ quantity Z g (g i) * 4 := by
  let f := fun k => (marks κ Z (loc k i.val)).card
  let A := Icc 1 (quantity Z g (g i))
  have ha : A.card = quantity Z g (g i) := by simp [A,Nat.card_Icc]
  have w (k) (m : k ∈ C) : f k ∈ A :=
    mem_Icc.mpr ⟨card_pos.mpr (y₀.some_marks (hc k m).hit),
      y₀.few_marks (hc k m).time (hc k m).inside⟩
  refine (fibres f 4 w ?_).trans_eq (by rw [ha])
  intro x _
  exact y₀.four (v:=v) (x:=x) i (fun k e => hc k (mem_filter.mp e).1)
    (fun k e => hv k (mem_filter.mp e).1) (fun _ e => (mem_filter.mp e).2)

theorem by_row (i : Fin n) :
    (remainder n (φ) (gaps L bad) i).card ≤
      ((visits n (φ) i (φ).1).card+1)*(quantity Z g (g i)*4) := by
  let f := fun k => (visits n (φ) i k).card
  let A := range (f (φ).1+1)
  let S := remainder n (φ) (gaps L bad) i
  have w (k) (m : k ∈ S) : f k ∈ A := by
    have o := origin y₀.raw y₀.part m
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (visit_le _ _ o.bound.le)))
  refine (fibres f (quantity Z g (g i)*4) w ?_).trans_eq (by rw [show A.card = _ from card_range _])
  intro v _
  exact y₀.by_visit (v:=v) i
    (fun _ e => origin y₀.raw y₀.part (mem_filter.mp e).1) (fun _ e => (mem_filter.mp e).2)
end Frame


end NR15.Exception
