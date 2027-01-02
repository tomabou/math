import NR15.Cut.Engine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}

variable {L : Ids}
local notation "φ" => Cut.gather n κ L

local notation "Λ" => orderTag n (Cut.gather n κ L)
local notation "Γ" => orderTag n κ


open NR15.Rudder
theorem measured (h : Hull.Given n d N H Q κ D p₀ μ m) (p : Mouth.Scale) (cap : Fin n → ℕ) (i : Fin n) :
    frequency κ (large p κ μ cap) i ≤ massAt (Meter.mark p) κ i := by
  let E := parts κ (chosenSet κ.1 (large p κ μ cap)) i
  let B := fun k => (κ.2.1.2 k).2.2.2.1.toNat * Meter.mark p (Old.area n κ k)
  have z : (∑ k ∈ E, 1) ≤ ∑ k ∈ E, B k := by
    refine sum_le_sum (fun k r => ?_)
    obtain ⟨v,_⟩ := mem_filter.mp r
    obtain ⟨b,e⟩ := mem_filter.mp v
    have t := h.span_pos (mem_range.mp b)
    change 0 < (κ.2.1.2 k).2.2.2.1 at t
    dsimp only [B]
    rw [Meter.mark,ite_eq_left (large_iff.mp e).2,mul_one]
    omega
  rw [sum_const,smul_eq_mul,mul_one] at z
  rw [massAt,← sum_filter]
  apply le_trans z
  apply sum_le_sum_of_subset
  intro k r
  obtain ⟨v,x⟩ := mem_filter.mp r
  exact mem_filter.mpr ⟨(mem_filter.mp v).1,x⟩

theorem volume (p : Mouth.Scale) (cap : Fin n → ℕ)
    (h : ∀ i : Fin n, frequency κ (large p κ μ cap) i ≤ b) :
    size p κ μ cap * p.2.2 ≤ Mouth.mass p (Set.univ : Set (Fin n)) * b := by
  let E := chosenSet κ.1 (large p κ μ cap)
  have l : ∑ _k ∈ E, p.2.2 ≤ ∑ k ∈ E, Mouth.mass p (Old.area n κ k) :=
    sum_le_sum fun k v => (large_iff.mp (mem_filter.mp v).2).2.le
  dsimp only [E] at l
  rw [sum_const,smul_eq_mul,count_bill] at l
  rw [Mouth.mass,sum_mul]
  have z : ∀ U : Set (Fin n), U = Set.univ → U.toFinset = univ := by
    intro U u;ext i;simp [Set.mem_toFinset,u]
  rw [z _ rfl]
  exact l.trans (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i))


end NR15.Cut
