import NR15.Canvas.Depth

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

/-- Kernels have only the selected axes and two auxiliary positions
per slot. No multiplication by the ambient columns is made here. -/
abbrev Pack (F : Type) := Book F × Grid F × Grid F

def core (x : Book F) : Pack F := (x,x.kernels.2,x.parts)

def square (x : Book F) : Book F := ((x.d,x.d),x.2)

theorem paid_core (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (y : ι → Book F) (h : ∀ i, 0 < (y i).d) :
    Paid F y (fun i => core (y i)) (fun i => wideTime s (y i).d (y i).d) := by
  let a := fun i => square (y i)
  let T := fun i => Book.cost s (a i)
  have d : ∀ i, 0 < (a i).d := h
  have e : ∀ i, (a i).d ≤ (a i).width := fun i => le_rfl
  have q := Paid.input (F:=F) (a:=y) (T:=T)
  have g : Paid F y a T := (q.fst.fst.pair q.fst.fst).pair q.snd
  have f := g.seq (Book.paid_kernels a d e hs P)
  have r := (g.pair f).seq (Book.paid_parts a d e hs)
  exact (q.pair (f.snd.pair r)).mono fun i => WideChoice.use_plain .. 

def val (x : Pack F) (i j : ℕ) :=
  if x.1.loc j < i+1 then x.2.1 (i+1) (x.1.loc j)
  else x.2.1 (i+1) i * x.1.column i j + dot x.2.2 x.1.contact x.1.d i j

theorem val_eq (a : i < x.d) (y : j < x.width) :
    val (core x) i j = x.result i j := by
  rw [Book.result,rectangle_in _ a y]
  simp only [Book.images,wide,rectangle_in _ a y]
  rfl


end NR15.Canvas
