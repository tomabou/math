import NR53.PageReproduce
import NR53.BisectCost

/-! The updated pivot always has coefficient one. For each other axis a single bisection locates the only possible nonzero entry in one split interval. -/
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

def pin (y : Draft F) (o : ℕ) :=
  (y.2.2.1.1 (y.2.2.2 o)).1

def test (y : Draft F) (k i j : ℕ) :=
  if decide (j < len y.2.1 k) then
    let o := cut y.2.1 k + j
    let h := twice ((y.1.flags o).2.2.1 - (y.1.flags (cut y.2.1 k)).2.2.1 +
      (y.1.flags o).2.2.2.1)
    !(decide (h ≤ (y.2.2.1.2 i k).1))
  else true

def whereAt (y : Draft F) (k i : ℕ) :=
  cut y.2.1 k + Bisect.boundary (test y k i) y.1.count

theorem pin_one (y : Draft F) (o : ℕ) : readCell y o (pin y o) = 1 := by
  unfold readCell Delayed.query pin
  rw [ite_eq_left rfl]

theorem at_first {p : ℕ → Bool} (h : j ≤ n) (a : ∀ b, p b = true ↔ j ≤ b) :
    Bisect.boundary p n = j := by
  obtain ⟨_,g,f⟩ := Bisect.spec ((a n).2 h)
  have t := (a _).1 g
  by_contra z
  have r := f (by omega)
  rw [(a _).2 (by omega)] at r
  contradiction

theorem detect {p : ℕ → Bool} {v : ℕ → ℤ} {u : ℤ}
    (h : j ≤ n) (w : j ≤ m) (a : Streak.Clock v m) (b : Streak.Slot v u j)
    (e : ∀ l < m, p l = true ↔ u < v (l+1)) (q : ∀ l, m ≤ l → p l = true) :
    Bisect.boundary p n = j := by
  apply at_first h
  intro l
  by_cases d : l < m
  · rw [e l d]
    constructor
    · intro f
      by_contra! z
      exact (not_le_of_gt f) ((a.mono z (by omega)).trans b.1)
    intro g
    exact b.2.trans_le (a.mono (by omega) (by omega))
  rw [q l (by omega)]
  exact iff_of_true rfl (by omega)

end Compressed
end Pages
end NR53.Postorder.Split
