import NR15.Flag.ArcCache
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

abbrev State (F : Type) := Loaded F × Mem (Result F)

def read (x : State F) (i j : ℕ) :=
  let a := x.2 (x.1.2.1 i)
  if x.1.1.1.mask i j then answer a (address a.1.1 i) j else 0

def state (x : Grove.Request F) : State F := (load x,cache x x.1.roots.1)

theorem read_eq (g : w.Sound) (a : i < w.count) (h : j < w.width) :
    read (state (w,C,G)) i j = take (placed (w,C,G)) i j := by
  obtain ⟨t,r,y⟩ := g.listed a
  change (if w.mask i j then answer (cache (w,C,G) w.roots.1 (w.tops i))
    (address (cache (w,C,G) w.roots.1 (w.tops i)).1.1 i) j else 0) = _
  by_cases q : w.mask i j = true
  · have v : j ∈ w.area (w.roots.2 t) := by
      rw [y]
      exact (g.picked a).2.2.2 (mem_filter.mpr ⟨mem_range.mpr h,q⟩)
    rw [ite_eq_left q,←y,cached r le_rfl]
    unfold take aim
    rw [here_eq a r y,ite_eq_left (show (placed (w,C,G)).1.1.1.mask i j = true from q)]
    let u := emit (w.piece t) C G
    have p : address u i < u.2.1.d := by
      obtain ⟨k,e,f⟩ := occurs a
      rw [←y] at e f
      change (w.piece t).slot k = i at f
      unfold u
      rw [←f,index_eq e]
      exact Strip.loc_lt e
    exact answer_eq u v p
  exact (ite_eq_right q).trans (ite_eq_right q).symm

def run (x : State F) :=
  rectangle x.1.1.1.count x.1.1.1.width (read x)

theorem result_eq (x : Grove.Request F) (g : x.1.Sound) :
    run (state x) = Canvas.masked x := by
  rw [←output_eq x g]
  exact rectangle_congr (fun _ _ a h => read_eq g a h)

end NR15.Canvas.Arc

