import GMP.Panels.Book

/-!
# Two adjacent minors at the changing step

Realization proceeds upward. The lower pair is already actual,
the upper pair is still virtual, and the partner in the current
pair carries its own flag. A central exit varies its column only.
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

abbrev Window (X : Type) := ℕ × (Bool × X) × (X × X) × X × X

namespace Window

variable {R X : Type} {n : ℕ}

def form (w : Window X) (row : Bool) : Face (Bool × X) :=
  if row then
    (w.1,true,w.2.1,(false,w.2.2.2.1),(false,w.2.2.2.2))
  else
    (w.1-1,false,w.2.1,(true,w.2.2.1.1),(true,w.2.2.1.2))

def numbers (w : Window (Fin n)) : Window ℕ :=
  (w.1,address w.2.1,(w.2.2.1.1.val,w.2.2.1.2.val),w.2.2.2.1.val,w.2.2.2.2.val)

theorem number_form (w : Window (Fin n)) (row : Bool) :
    form (numbers w) row = Face.recode address (form w row) := by cases row <;> rfl

theorem side (w : Window X) (row : Bool) : (form w row).2.1 = row := by cases row <;> rfl

structure Fits (A : Table R R) (N : Names n R) (h : ℕ) (w : Window (Fin n))
    (x : R) : Prop where
  inlet : Cross (A x) (A (N.atFlag w.2.1)) (N.actual w.2.2.1.1) (N.actual w.2.2.1.2)
  outlet : w.1 < h →
    Cross (A (N.unit w.2.2.2.1)) (A (N.unit w.2.2.2.2)) x (N.atFlag w.2.1)

variable {A : Table R R} {N : Names n R} {T : Fin n → R → Bit}
  {w : Window (Fin n)} {h : ℕ} {x y : Fin n} {row : Bool}
  {xs : List (Fin n)}

theorem Fits.present (old : Fits A N h w (N.unit x)) (valid : row = true → w.1 < h) :
    Face.value A (Face.recode N.atFlag (form w row)) (N.unit x) ≠ 0 := by
  cases row
  · exact Face.column.mpr old.inlet
  · exact Face.row.mpr (old.outlet (valid rfl))

theorem Fits.replace (old : Fits A N h w (N.unit x))
    (entries : Triangular A N row x xs T)
    (good : First (fun z =>
      Face.trial A (Face.recode N.atFlag (form w row)) (T z) ≠ 0) xs y) :
    Fits A N h w (N.actual y) := by
  have fixed := entries.fixed y good.mem
  have strong : Triangular A N (Face.recode N.atFlag (form w row)).2.1 x xs T := by
    simpa only [Face.recode,side] using entries
  have test := strong.passes good
  cases row
  · refine ⟨Face.column.mp test,?_⟩
    intro bound
    have a := congrFun fixed (N.unit w.2.2.2.1)
    have b := congrFun fixed (N.unit w.2.2.2.2)
    change A _ (N.actual y) = A _ (N.unit x) at a b
    unfold Cross
    rw [a,b]
    exact old.outlet bound
  · have common : A (N.actual y) = A (N.unit x) := fixed
    exact ⟨by rw [common]; exact old.inlet,fun _ => Face.row.mp test⟩

theorem Fits.same (old : Fits A N h w (N.unit x)) (eq : N.actual x = N.unit x) :
    Fits A N h w (N.actual x) := eq.symm ▸ old

end Window
end GMP.Panels.Commit
