import NR53.SparsePressPlaced

/-! Direct single-entry access to the translated tape. An index into the old directory always uses the old stride. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs.Short
open Finset Nested Postorder Postorder.Split PartialMove Elim Branched
variable {F : Type} [Field F] [DecidableEq F]
  {x : Branched.Shrink F} {d : Table} {a b i j k m n o r t : ℕ} {s : Mem ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

abbrev Issue (F : Type) := Branched.Shrink F × Table × Mem ℕ

structure Sound (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) : Prop where
  valid : Runs.Valid x.order d
  reserved : Restart.Reserved x
  tracks : Pages.Compressed.Tracks x.2.2 d s

def position (x : Branched.Shrink F) (s : Mem ℕ) (k i : ℕ) :=
  s (k*x.2.2.2.1.1 + x.label i)

def coef (x : Branched.Shrink F) (o i : ℕ) := x.2.2.2.2 o (x.label i)
def bit (x : Branched.Shrink F) (o i : ℕ) := (x.entries o).2.2.2.2 (x.label i)
def point (x : Branched.Shrink F) (o : ℕ) := x.pos (x.entries o).1
def peak (x : Branched.Shrink F) (d : Table) (k : ℕ) := point x (tip d k)

theorem flag (h : o < x.count) : x.order.flags o = x.note o :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) x.note h

theorem center (h : o < x.count) : x.order.pin o = point x o :=
  congrArg Prod.fst (flag h)

theorem active (h : o < x.count) (e : i < x.width) :
    i ∈ x.order.1.shape.area o ↔ bit x o i = true := by
  rw [area_iff h,flag h, and_iff_right (show i < x.order.width from e)]
  exact iff_of_eq (congrArg (· = true) (tab_in false (bit x o) e))

theorem sample (h : o < x.count) (e : i < x.width) :
    x.order.1.1.2.2 o i = coef x o i := rectangle_in (coef x) h e

namespace Sound
variable (v : Sound x d s)
include v

theorem fixed_peak (b : k < d.1) : rankAt x.order d k = peak x d k :=
  center (v.valid.blocks.room b)

theorem equal (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1)) :
    point x o = peak x d k :=
  (center (u.trans_le (v.valid.blocks.upper b))).symm.trans
    ((v.valid.blocks.same k b o l u).trans (v.fixed_peak b))

theorem appears (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1))
    (e : i < x.width) (a : i ≠ peak x d k) (z : coef x o i ≠ 0) :
    position x s k i = o := by
  obtain ⟨r,h⟩ := v.reserved i e
  apply v.tracks k b o l u _ r _ z
  intro t
  change x.label i = (x.entries o).1 at t
  exact a (h.symm.trans ((congrArg x.pos t).trans (v.equal b l u)))

theorem off_peak (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1))
    (e : i < x.width) (a : i ≠ peak x d k) (z : position x s k i ≠ o) :
    coef x o i = 0 := by
  by_contra p
  exact z (v.appears b l u e a p)

end Sound

end NR53.Contacts.Remap.Runs.Short
