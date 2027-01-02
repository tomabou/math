import NR15.Revive.Family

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

variable {w : Mem ℕ}

def expand (b c : Board) (w : Mem ℕ) :=
  tab 0 (extent c) fun i => if i < extent b then w i else marks c i
def fresh (b c : Board) := sites c \ cols b

theorem quick_expand :
    Quick F (fun a : Board × Board × Mem ℕ => extent a.2.1)
      (fun a => expand a.1 a.2.1 a.2.2) := by
  have h := Quick.fixed (F:=F) (fun a : Board × Board × Mem ℕ => extent a.2.1) Fixed.var
  have z := h.second.first.after quick_marks fun _ => le_rfl
  let X := (Board × Board × Mem ℕ) × Mem ℕ
  exact (h.pair z).after (tab_quick (n:=fun x : X => extent x.1.2.1) (z:=fun _ => 0)
    (f:=fun x => if x.2 < extent x.1.1.1 then x.1.1.2.2 x.2 else x.1.2 x.2)
      (by circuit) (by circuit) (by circuit)) fun _ => le_rfl

namespace Adds
variable (h : Adds b D c D')
include h
theorem tr (v : i ∈ cols b) : i ∈ cols c :=
  col.mpr ⟨h.sub (Gate.sub _ v),h.cut.le.trans (col.mp v).2⟩

theorem before (v : i ∈ cols c) : i < extent b ↔ i ∈ cols b :=
  ⟨fun s => col.mpr ⟨h.low _ (Gate.sub _ v) s,h.cut.ge.trans (col.mp v).2⟩,
    fun y => (row.mp (Gate.sub _ y)).1⟩

theorem read (v : i ∈ cols b) : axis c D' i = axis b D i := by
  funext j
  by_cases g : j ∈ rows b
  · exact h.values _ v _ g
  have a : axis b D i j = 0 := by_contra fun y => g (axis_mem y).1
  rw [a]
  exact by_contra fun y => g (h.low _ (axis_mem y).1
    ((axis_mem y).2.trans (row.mp (Gate.sub _ v)).1))

theorem eq (v : i ∈ cols c) (s : j ∈ cols c) (l : family c i = family c j) :
    i ∈ cols b ↔ j ∈ cols b :=
  ⟨fun p => by_contra fun r => h.fresh _ p _ s r l,
    fun p => by_contra fun r => h.fresh _ p _ v r l.symm⟩

theorem chief_in (v : i ∈ cols c) : chief c i ∈ cols b ↔ i ∈ cols b :=
  h.eq ((origin c).mem _ v) v (chief_family v)

theorem at_old (v : i ∈ cols b) (w : Mem ℕ) :
    seed (expand b c w) i = seed w i := by
  have m := (row.mp (Gate.sub b v)).1
  show (if expand b c w i = 0 then i else expand b c w i - 1) = _
  rw [expand,tab_in _ _ (m.trans_le h.extent_le),ite_eq_left m];rfl

theorem at_new (v : i ∈ cols c) (n : i ∉ cols b) (w : Mem ℕ) :
    seed (expand b c w) i = chief c i := by
  show (if expand b c w i = 0 then i else expand b c w i - 1) = _
  rw [expand,tab_in _ _ (row.mp (Gate.sub c v)).1,
    ite_eq_right (fun y => n ((h.before v).mp y))];rfl

theorem chief_old (v : i ∈ cols b) : chief c i = chief b i := by
  have z := h.tr v
  have x := (origin b).mem _ v
  have y := (h.chief_in z).mpr v
  have w := (chief_eq (h.tr x) z).mpr ((h.copies _ x _ v).mpr (chief_family v))
  have r := (chief_eq y v).mpr ((h.copies _ y _ v).mp (chief_family z))
  exact le_antisymm (w ▸ (origin c).low _ (h.tr x)) (r ▸ (origin b).low _ y)
end Adds

end NR15.Gate
