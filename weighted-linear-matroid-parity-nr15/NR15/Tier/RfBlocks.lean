import NR15.Tier.ReLayers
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


def matchesAt (y : Schedule) (q t k : ℕ) :=
  (y.1 k).1 && decide ((y.1 k).2 = q) && decide (y.2 k = t)

def selected (κ : Replace.Packet F) (y : Schedule) (q t : ℕ) :=
  enumerate (matchesAt y q t) κ.1

def timeAt (κ : Replace.Packet F) (y : Schedule) (q t : ℕ) :=
  scan (0:ℤ) fun k w => if matchesAt y q t k then w + (κ.2.1.2 k).2.2.2.1 else w

def times (κ : Replace.Packet F) (y : Schedule) :=
  tab (0:ℤ) κ.1 fun k => timeAt κ y (y.1 k).2 (y.2 k) k

local notation "slots₀" => selected κ y q t

theorem increasing (a₀ : k < l) (b₀ : l < (slots₀).1) :
    (slots₀).2 k < (slots₀).2 l :=
  Postorder.Split.Pages.enum_lt (matchesAt y q t) κ.1 a₀ b₀

namespace Labels
variable (z : Labels n κ μ y)

include z
theorem test (e : k < κ.1) : matchesAt y q t k ↔ Member κ μ y q t k := by
  simp only [matchesAt,Bool.and_eq_true,decide_eq_true_eq,z.chosen _ e,z.band _ e,Member]

theorem inside (a₀ : k < (slots₀).1) :
    (slots₀).2 k ∈ pieces κ μ y q t := by
  have v₁ := (enumerate_spec (matchesAt y q t) κ.1).valid k a₀
  exact mem_piece.mpr ⟨v₁.1,(z.test v₁.1).mp v₁.2⟩

theorem covers (e : k ∈ pieces κ μ y q t) :
    ∃ j < (slots₀).1, (slots₀).2 j = k := by
  have p := mem_piece.mp e
  exact (enumerate_spec (matchesAt y q t) κ.1).all _ p.1 ((z.test p.1).mpr p.2)

theorem section_eq :
    Height.slots (slots₀).2 (slots₀).1 = pieces κ μ y q t := by
  ext i
  simp only [Height.slots,mem_image,mem_range]
  exact ⟨by rintro ⟨k,h,rfl⟩;exact z.inside h,fun h => z.covers h⟩

theorem length_eq : (slots₀).1 = #(pieces κ μ y q t) := by
  rw [← z.section_eq,Height.slots,card_image_of_injOn,card_range]
  exact fun _ a _ b e => (enumerate_spec (matchesAt y q t) κ.1).inject _ (mem_range.mp a) _ (mem_range.mp b) e

theorem vacant (a₀ : k+1 < (slots₀).1) (v₁ : (slots₀).2 k < u)
    (v₂ : u < (slots₀).2 (k+1)) : u ∉ pieces κ μ y q t := by
  intro p
  obtain ⟨j,a₀',rfl⟩ := z.covers p
  rcases le_total j k with e|e
  · rcases e.eq_or_lt with rfl|e
    · omega
    exact (increasing e (Nat.lt_of_succ_lt a₀)).not_ge v₁.le
  rcases e.eq_or_lt with rfl|e
  · omega
  rcases Nat.eq_or_lt_of_le e with rfl|e
  · exact (lt_irrefl _) v₂
  exact (increasing e a₀').not_ge v₂.le

theorem stamp (e : k ∈ pieces κ μ y q t) : times κ y k = timeAt κ y q t k := by
  have p := mem_piece.mp e
  rw [times,tab_in _ _ p.1,z.band _ p.1,p.2.1.2,p.2.2]

theorem rest (a₀ : k < l) (b₀ : l < κ.1)
    (f : ∀ j, k < j → j < l → j ∉ pieces κ μ y q t) :
    timeAt κ y q t l = timeAt κ y q t (k+1) := by
  induction l, a₀ using Nat.le_induction with
  | base => rfl
  | succ l c ih =>
    have s : ¬ matchesAt y q t l :=
      fun w => f l c (Nat.lt_succ_self _) (mem_piece.mpr ⟨Nat.lt_of_succ_lt b₀,
        (z.test (Nat.lt_of_succ_lt b₀)).mp w⟩)
    rw [timeAt,scan,ite_eq_right s]
    exact ih (Nat.lt_of_succ_lt b₀) (fun _ x v => f _ x (Nat.lt_succ_of_lt v))

theorem spacing (a₀ : k+1 < (slots₀).1) :
    times κ y ((slots₀).2 (k+1)) = times κ y ((slots₀).2 k) +
      lengthAt (Γ) ((slots₀).2 k) := by
  have r := z.inside a₀
  have p := z.inside (Nat.lt_of_succ_lt a₀)
  have f := mem_piece.mp p
  rw [z.stamp r,z.stamp p,z.rest (increasing (Nat.lt_succ_self _) a₀)
    (mem_piece.mp r).1 (fun _ v w => z.vacant a₀ v w),timeAt,scan,
    ite_eq_left ((z.test f.1).mpr f.2)]
  rfl

end Labels
end NR15.Spur

