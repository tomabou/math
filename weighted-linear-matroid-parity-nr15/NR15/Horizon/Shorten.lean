import NR15.Horizon.Meter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}

namespace Crop

theorem in_row (r : m ≤ extent c) : i ∈ rows (crop c m) ↔ i ∈ rows c ∧ i < m := by
  simp only [row,crop,extent,Gate.board,active] at *
  exact ⟨fun h => ⟨⟨h.1.trans_le r,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem in_col (r : m ≤ extent c) : i ∈ cols (crop c m) ↔ i ∈ cols c ∧ i < m := by
  rw [col,in_row r,col,and_right_comm];rfl

theorem axis_eq (r : m ≤ extent c) (v : j ∈ cols (crop c m)) (h : i ∈ rows (crop c m)) :
    axis (crop c m) D j i = axis c D j i := by
  have a₀ := ((in_col r).mp v).1
  have h₁ := ((in_row r).mp h).1
  have e : gate (crop c m) j i = gate c j i := by
    rw [Bool.eq_iff_iff];simp only [gate_iff,existsAt_iff,v,a₀,h,h₁,true_and]
    rfl
  rw [axis,axis,e];rfl

theorem ep (r : m ≤ extent c) (h : i ∈ rows (crop c m)) :
    endpoint (crop c m) D t k i = endpoint c D t k i := by
  have e : existsAt (crop c m) i (target t k).2 = existsAt c i (target t k).2 := by
    rw [Bool.eq_iff_iff];simp only [existsAt_iff,h,((in_row r).mp h).1,true_and];rfl
  rw [endpoint,endpoint,e];rfl

theorem firm (r : m ≤ extent c) (z : Firm c D) : Firm (crop c m) D := by
  refine ⟨?_,?_⟩
  · intro j v i h g
    rw [axis_eq r v h] at g
    exact z.pure _ ((in_col r).mp v).1 _ ((in_row r).mp h).1 g
  intro i v j y e
  obtain ⟨l,g⟩ := z.same i ((in_col r).mp v).1 j ((in_col r).mp y).1 e
  exact ⟨l,fun k h => by rw [axis_eq r v h,axis_eq r y h,g _ ((in_row r).mp h).1]⟩

theorem adds (z : RawAdds b D c D') (l : extent b ≤ m) (r : m ≤ extent c) :
    RawAdds b D (crop c m) D' := by
  have e : rows b ⊆ rows (crop c m) :=
    fun _ v => (in_row r).mpr ⟨z.sub v,(row.mp v).1.trans_le l⟩
  refine ⟨e,z.cut,fun _ v => z.low _ ((in_row r).mp v).1,l,z.sources_le,firm r z.firm,
    z.output,z.input,z.copies,fun i v j h => z.fresh _ v _ ((in_col r).mp h).1,?_⟩
  intro j v i w₁
  have h := (in_col r).mpr ⟨z.cols_le v,(row.mp (Gate.sub _ v)).1.trans_le l⟩
  rw [axis_eq r h (e w₁),z.values _ v _ w₁]

theorem leader (r : m ≤ extent c) (h : i ∈ cols (crop c m)) :
    chief (crop c m) i = chief c i := by
  have ⟨v,l⟩ := (in_col r).mp h
  have y := (origin (crop c m)).mem _ h
  have z := (in_col r).mpr ⟨(origin c).mem _ v,((origin c).low _ v).trans_lt l⟩
  have p₁ := (chief_eq ((in_col r).mp y).1 v).mpr (chief_family h)
  have p₂ := (chief_eq z h).mpr (chief_family v)
  exact le_antisymm (p₂ ▸ (origin _).low _ z) (p₁ ▸ (origin _).low _ ((in_col r).mp y).1)

theorem site (r : m ≤ extent c) :
    i ∈ sites (crop c m) ↔ i ∈ sites c ∧ i < m := by
  rw [sites,sites,(origin _).leaders_iff,(origin _).leaders_iff]
  constructor
  · rintro ⟨v,g⟩
    exact ⟨⟨((in_col r).mp v).1,(leader r v).symm.trans g⟩,((in_col r).mp v).2⟩
  rintro ⟨⟨v,g⟩,l⟩;have y := (in_col r).mpr ⟨v,l⟩
  exact ⟨y,(leader r y).trans g⟩
end Crop

end NR15.Gate
