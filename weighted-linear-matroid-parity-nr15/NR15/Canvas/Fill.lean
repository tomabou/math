import NR15.Canvas.Kernel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

abbrev Entry (F : Type) := (Mem ℕ × ℕ) × Pack F
def blank (F : Type) [Field F] : Entry F :=
  let v := fun _ : ℕ => 0
  let c := fun _ _ : ℕ => (0:F)
  ((v,0),((0,0),(v,v,v),c,c),c,c)

def emit (b : Strip) (C G : Grid F) : Entry F :=
  ((bucket b.slot (fun _ => true) b.len,b.width), core (b.book C G))

def fill (w : Grove) (C G : Grid F) :=
  scan (fun _ => blank F)
    (fun t a => store a (w.roots.2 t) (emit (w.piece t) C G))

def address (b : Entry F) (i : ℕ) := b.2.1.loc (b.1.2+(b.1.1 i - 1))

theorem filled (a : t < n) (b : n ≤ w.roots.1) :
    fill w C G n (w.roots.2 t) = emit (w.piece t) C G := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (fill w C G n) (w.roots.2 n) (emit (w.piece n) C G) _ = _
    by_cases u : t = n
    · rw [u,store_same]
    · rw [store_other _ _ (fun h => u (root_inj (a.trans_le b) b h)),ih (by omega) (by omega)]

theorem index_eq (v : r < (w.piece t).len) :
    address (emit (w.piece t) C G) ((w.piece t).slot r) = (w.piece t).loc r := by
  change (w.piece t).address ((w.piece t).width +
    ((w.pack C G t).1 ((w.piece t).slot r) - 1)) = _
  rw [index_at v,Nat.add_sub_cancel]


end NR15.Canvas
