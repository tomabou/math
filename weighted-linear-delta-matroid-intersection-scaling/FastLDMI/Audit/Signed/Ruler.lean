import FastLDMI.Audit.Signed.Motion
import FastLDMI.Window.Ruler.Scale

/-!
# Width threshold from digit costs and terminal prices

The cut-off for the width search is formed by two charged scalar
accumulations. Every returning sum is a sum of the absolute values on
a suffix. In the bound, the factor depending on a dimension counts
summands. The operation on a digit is a subtraction and a fixed
quadrupling.
-/
open LDMI Finset
namespace FastLDMI.Audit.Signed
open Gliding.Ruler

variable {T I V : Type} {A B C : ℤ} {α : I → ℤ} {p : I → Scaling.Mark} {δ : T → ℤ}

theorem mark_box {J : ℕ} (b : ∀ i, Scaling.BoundedMark J (p i).z) :
    Box (fun i => (p i).z) ((Scaling.base J:ℤ)+J) := by
  intro i
  rw [abs_of_nonneg (b i).nonneg]
  exact (b i).2

theorem digit_box (a : Box α A) (b : Box (fun i => (p i).z) B) (i : I) :
    |α i - (p i).z| ≤ A+B ∧ |(digit α p i).value| ≤ 4*(A+B) := by
  have l := (abs_sub _ _).trans (add_le_add (a i) (b i))
  change _ ∧ |4*(α i - (p i).z)| ≤ _
  rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 4)]
  exact ⟨l,mul_le_mul_of_nonneg_left l (by decide)⟩

theorem accumulating (f : V → MM.Result ℤ) (a : Box (fun i => (f i).value) A)
    (l : List V) : ((accumulate f l).value : ℤ) ≤ l.length*A := by
  induction l with
  | nil => simp [accumulate]
  | cons i l ih =>
    simp only [accumulate,List.length_cons,Nat.cast_add,Nat.cast_one,Int.natCast_natAbs,
      add_mul,one_mul]
    have hi : |(f i).value| ≤ A := a i
    omega

theorem threshold [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    (i₀ : Axis I) (t₀ : Axis T) (a : Box α A) (b : Box (fun i => (p i).z) B) (c : Box δ C) :
    let z := scale i₀ t₀ α p δ
    z.value = ceiling α p δ ∧ z.cost ≤ 40*(i₀.len+t₀.len+1) ∧
      (z.value : ℤ) ≤ i₀.len*(4*(A+B)) + t₀.len*C + 1 := by
  obtain ⟨v,k⟩ := scale_ok i₀ t₀ α p δ
  refine ⟨v,k,?_⟩
  have r := accumulating (digit α p) (fun i => (digit_box a b i).2) i₀.indices
  have s := accumulating (fee δ) c t₀.indices
  simp only [Gliding.Ruler.scale,Nat.cast_add,Nat.cast_one,Axis.len]
  exact add_le_add (add_le_add r s) le_rfl

end FastLDMI.Audit.Signed
