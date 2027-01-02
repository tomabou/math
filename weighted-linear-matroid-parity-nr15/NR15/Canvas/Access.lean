import NR15.Canvas.Read
import NR15.Canvas.Fill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

abbrev Panel (F : Type) := Grove.Loaded F × Mem (Entry F)
def here (y : Panel F) (i : ℕ) := y.2 (y.1.2.1 i)
def aim (y : Panel F) (i j : ℕ) : Lookup F := ((here y i).2,address (here y i) i,j)
def take (y : Panel F) (i j : ℕ) :=
  if y.1.1.1.mask i j then val (aim y i j).1 (aim y i j).2.1 j else 0
def placed (y : Grove.Request F) : Panel F :=
  (load y,fill y.1 y.2.1 y.2.2 y.1.roots.1)
def output (y : Panel F) :=
  rectangle y.1.1.1.count y.1.1.1.width (take y)

theorem here_eq (a : i < w.count) (v : t < w.roots.1) (b : w.roots.2 t = w.tops i) :
    here (placed (w,C,G)) i = emit (w.piece t) C G := by
  change fill w C G _ (w.tops i) = _
  rw [← b,filled v le_rfl]

theorem cap (d : Short w h) (a : i < w.count) :
    (here (placed (w,C,G)) i).2.1.d ≤ #w.live+2*h := by
  obtain ⟨t,v,b⟩ := d.toSound.listed a
  rw [here_eq a v b]
  exact d.degree v

theorem take_eq (d : w.Sound) (a : i < w.count) (y : j < w.width) :
    take (placed (w,C,G)) i j = if w.mask i j then w.answers C G i j else 0 := by
  obtain ⟨t,l,h⟩ := d.listed a
  obtain ⟨r,u,p⟩ := occurs a
  rw [← h] at u p
  change (w.piece t).slot r = i at p
  unfold take aim
  rw [here_eq a l h,← p,index_eq u,answer_at l u,Strip.serve,tab_in _ _ u]
  have q : j < ((w.piece t).book C G).width := y.trans_le (w.piece t).width_le
  exact congrArg (fun v => if w.mask ((w.piece t).slot r) j then v else 0)
    (val_eq (x:=(w.piece t).book C G) (Strip.loc_lt u) q)


end NR15.Canvas
