import NR53.PageSparseFill
import NR53.PageSparseClock

/-! The sparse writes reproduce every value of the rectangular output, including its zero extension beyond the dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}

open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}

variable {U : List (Fin x.width)} {δ : ℝ}

open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

theorem recover (h : Covered y₀) : cells y₀ = ideal y₀ := by
  let y := y₀
  funext o i
  by_cases b : o < y.1.count
  · by_cases a : i < y.1.width
    · by_cases e : i = pin y o
      · subst i
        apply keep y (Nat.zero_le _)
        change emptyGrid y o (pin y o) = ideal y o (pin y o)
        rw [emptyGrid,tab_in _ _ b,seed,ite_eq_left (decide_eq_true a),store_same,
          ideal,rectangle_in _ b a,pin_one]
      by_cases c : readCell y o i = 0
      · apply keep y (Nat.zero_le _)
        change emptyGrid y o i = ideal y o i
        rw [emptyGrid,tab_in _ _ b,seed,ideal,rectangle_in _ b a,c]
        split
        · rw [store_other _ _ e]
        exact rfl
      obtain ⟨u,p⟩ := h o b i e c
      exact record y b a u p
    apply keep y (Nat.zero_le _)
    change emptyGrid y o i = ideal y o i
    rw [emptyGrid,tab_in _ _ b,ideal,rectangle,tab_in _ _ b,tab_out _ _ (le_of_not_gt a),seed]
    split
    next q => rw [store_other _ _ (show i ≠ pin y o from fun z => a (z ▸ of_decide_eq_true q))]
    exact rfl
  apply keep y (Nat.zero_le _)
  change emptyGrid y o i = ideal y o i
  rw [emptyGrid,tab_out _ _ (le_of_not_gt b),ideal,rectangle,tab_out _ _ (le_of_not_gt b)]

theorem output_cells (v : ValidInput lit x U) :
    cells (draft x (update lit x)) = x.newCols :=
  (recover (exact_cover v)).trans (congrArg Prod.snd (congrArg Prod.snd (reproduce v)))

end Compressed
end Pages
end NR53.Postorder.Split
