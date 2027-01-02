import NR15.Tier.RiCash
import NR15.Tier.RjVolume
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

local notation "slots₀" => selected κ y q t

variable {e : Bool}

structure Profile (n d a b : ℕ) : Prop where
  kind : a = n ∨ a = d
  cols : b ≤ n
  rows : a ≤ n
  thin : min b a ≤ d

theorem Profile.left (w : d ≤ n) : Profile n d d n :=
  ⟨Or.inr rfl,le_rfl,w,min_le_right ..⟩
theorem Profile.right (w : d ≤ n) : Profile n d n d :=
  ⟨Or.inl rfl,w,le_rfl,min_le_left ..⟩

def unitFee (n a b N H : ℕ) (κ : Replace.Packet F) (y : Schedule) (q t : ℕ) :=
  64*N + if 0 < (selected κ y q t).1 then
    64*(N*((selected κ y q t).1 + H*debt n κ y q t) +
      Compact.count (directory κ a t)*(H+logFactor N+b+1))
  else 0

theorem charge_eq (l : 0 < (slots₀).1) (n a b N H : ℕ) :
    unitFee n a b N H κ y q t =
      ticket N H b (slots₀).1 (Compact.count (directory κ a t)) (debt n κ y q t) := by
  rw [unitFee,ticket,ite_eq_left l]; ring

theorem rotate (e : Bool) (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ range k, f (Height.pos e k j) = ∑ j ∈ range k, f j := by
  refine sum_bij' (fun j _ => Height.pos e k j) (fun j _ => Height.pos e k j)
    (fun _ h => mem_range.mpr (Height.pos_lt _ (mem_range.mp h)))
    (fun _ h => mem_range.mpr (Height.pos_lt _ (mem_range.mp h)))
    ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro j b
    have := mem_range.mp b
    cases e <;> simp [Height.pos] <;> omega

namespace Engine
variable (h : Engine n d N H Q κ μ m)
include h

theorem wide : 0 < N := (NeZero.pos n).trans_le h.cols

theorem desk (v₀ : Profile n d a b) : a*b ≤ N*(H*H) := by
  have t₀ := v₀.thin.trans h.rank
  rcases min_le_iff.mp t₀ with u₀|u₀
  · exact Nat.mul_le_mul (v₀.rows.trans h.cols) u₀
  rw [mul_comm]
  exact Nat.mul_le_mul (v₀.cols.trans h.cols) u₀

theorem collected (z : Labels n κ μ y) (v₀ : Profile n d a b) (q : ℕ) :
    ∑ t ∈ range κ.1, unitFee n a b N H κ y q t ≤ sheet N H Q := by
  let C := carriers κ y q
  let k := fun t => (selected κ y q t).1
  let l := fun t => Compact.count (directory κ a t)
  let p := debt n κ y q
  let f := H+logFactor N+b+1
  have c := total_le h.positive (v₀.rows.trans h.cols) (v₀.cols.trans h.cols)
    (h.desk v₀) ((z.totals q).trans h.tall) h.tall h.count
    (h.volume z v₀.rows q) (h.surcharges z q)
  apply le_trans (le_of_eq _) c
  unfold unitFee
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter]
  change κ.1*(64*N) + ∑ t ∈ C, 64*(N*(k t+H*p t)+l t*f) =
    64*(N*((∑ t ∈ C, k t)+κ.1+H*∑ t ∈ C, p t)+(∑ t ∈ C, l t)*f)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    sum_add_distrib,← Finset.mul_sum]
  ring

theorem bill (z : Labels n κ μ y) (v₀ : Profile n d a b) (q : ℕ) (e : Bool) (δ : ℝ) :
    ∑ j ∈ range κ.1, adjust δ H (unitFee n a b N H κ y q (Height.pos e κ.1 j)) ≤
      adjust δ H (sheet N H Q) := by
  have w := (rotate e (unitFee n a b N H κ y q) κ.1).trans_le (h.collected z v₀ q)
  have r := adjust_mono w δ H
  simpa only [adjust,Nat.cast_sum,Finset.mul_sum] using r

end Engine
end NR15.Spur

