import NR53.InitLabPeriodInPort
import NR53.RibbonRead
import NR53.PeelTraverse
import NR53.WideLabUpperFlat

/-! Each retained postorder entry contains a row whenever all one- and two-axis records were removed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
variable {E : Matrix (Fin n) (Fin n) F} {mask : Mem Bool}
namespace Bound

def RowsWithin (x : Refill.File F) (n o d : ℕ) :=
  ∀ k, o ≤ k → k < o+d → ¬Spin.Fold.Tiny (Reduce.Peel.zone n x.tape k) →
    ∃ i < x.rows, (x.flags k).2.2.2.2 i = true

theorem RowsWithin.empty : RowsWithin x n o 0 := by
  intro k h q
  omega

theorem RowsWithin.join (u : RowsWithin x n o d) (w : RowsWithin x n (o+d) h) :
    RowsWithin x n o (d+h) := by
  intro k y z
  by_cases t : k < o+d
  · exact u k y t
  exact w k (le_of_not_gt t) (by omega)

theorem RowsWithin.push {t : ℤ} {f : Fin n → F}
    (u : RowsWithin x n o d) (q : j ∈ L) (g : Phys.binary (rowBits n x.rows) L)
    (e : (tag x n).Known (o+d) L π p s t j f B) :
    RowsWithin x n o (d+1) := by
  intro k y z w
  by_cases r : k < o+d
  · exact u k y r w
  have v : k = o+d := by omega
  subst k
  have a : Reduce.Peel.zone n x.tape (o+d) = L := Set.ext e.area
  rw [a] at w
  obtain ⟨i,b,h⟩ := Bands.has_row q g (Bands.wide_of_shape q w)
  exact ⟨i.val,of_decide_eq_true h,(e.area i).mpr b⟩

theorem rows_real (u : Spin.Taped (tag x n).Known a o α π p s P B)
    (v : ∀ i ∈ α.zone, s i = tones n x.rows i) : RowsWithin x n o α.nodes := by
  induction u with
  | void | pair => exact .empty
  | merge _ _ _ y z => exact (y (fun _ h => v _ (.inl h))).join (z (fun _ h => v _ (.inr h)))
  | raise w t j _ _ _ _ _ r e y =>
    exact (y v).push j (short_node w.built v j (r _ t)) e
  | adjust _ _ e y => exact y fun i h => (e i h).2.2.trans (v _ h)

theorem rows_upper (u : Upper.Taped (tag x n).Known a o X ρ π p s P B)
    (f : X.FitsLeaves π s) (v : ∀ i ∈ X.zone, s i = tones n x.rows i) :
    RowsWithin x n o X.nodes := by
  induction u with
  | real r => exact rows_real r v
  | cut => exact .empty
  | merge _ _ _ y z =>
    exact (y f.1 (fun _ h => v _ (.inl h))).join (z f.2 (fun _ h => v _ (.inr h)))
  | raise w t j _ _ _ _ _ r e y =>
    exact (y f v).push j (upper_short_node w.built f v j (r _ t)) e
  | adjust _ _ e y =>
    exact y (f.congr (fun _ q => ⟨(e _ q).1.symm,(e _ q).2.2.1.symm⟩))
      (fun i h => (e i h).2.2.1.trans (v _ h))

theorem Face.has_row (q : Face x root X E p P B) (a₀ : x.count = X.nodes)
    (w : Reduce.Peel.Wide n x.tape) :
    ∀ k < x.count, ∃ i < x.rows, (x.flags k).2.2.2.2 i = true :=
  fun k h => rows_upper q.tape.kept.taped q.leaves (fun _ _ => rfl)
    k (Nat.zero_le _) (by omega) (w k h)

end Bound

end NR53.Branched.Rescan.Period
