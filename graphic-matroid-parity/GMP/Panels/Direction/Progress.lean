import GMP.Panels.Direction.Palette
import GMP.Panels.Advance
import GMP.Panels.Expand

/-!
# One surviving direction across a pivot

A nonzero coordinate after the Schur update forces the corresponding
row to have been independent of both pivot rows. In the physical
board we then expand the pivot copy, recovering an old virtual
witness without changing the surviving name.
-/

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

variable {R : Type} {A C : Board R} {i j a b : R} {h : ℕ} {p : A.Path h}
  {sg : UnitStep.Pivot R Bit} {name : Fin n → R}

theorem contact (piv : A.Possible sg.e sg.f)
    (l : A.Possible a sg.e) (r : A.Possible a sg.f)
    (nm : sg.update (A.A i) a ≠ 0)
    (hit : A.A j sg.e ≠ 0 ∨ A.A j sg.f ≠ 0)
    (gone : ∀ z, sg.update (A.A j) z = 0) :
    A.Possible i j := by
  by_contra no
  apply nm
  rcases hit with e|e
  · apply mul_right_cancel₀ e
    rw [sg.mix (Board.tied no l) rfl (Board.tied no piv.swap),gone,mul_zero,zero_mul]
  · apply mul_right_cancel₀ e
    rw [sg.mix (Board.tied no r) (Board.tied no piv) rfl,gone,mul_zero,zero_mul]

def Spared (p : A.Path h) (a : R) (d : ℕ) :=
  A.Possible a (p.pair d).1 ∧ A.Possible a (p.pair d).2

theorem spared_step (prev : Spared p a d) (lt : d < h)
    (cell : (p.pivot d lt).update (A.A i) a ≠ 0) : Spared p i (d+1) := by
  let g := p.minor d lt
  have first : A.A (p.pair (d+1)).1 (p.pair d).1 ≠ 0 ∨
      A.A (p.pair (d+1)).1 (p.pair d).2 ≠ 0 := by
    by_cases e : A.A (p.pair (d+1)).1 (p.pair d).1 = 0
    · exact .inr (fun t => g (by rw [e,t,zero_mul,zero_mul]))
    exact .inl e
  have last : A.A (p.pair (d+1)).2 (p.pair d).1 ≠ 0 ∨
      A.A (p.pair (d+1)).2 (p.pair d).2 ≠ 0 := by
    by_cases e : A.A (p.pair (d+1)).2 (p.pair d).1 = 0
    · exact .inr (fun t => g (by rw [e,t,mul_zero,mul_zero]))
    exact .inl e
  exact ⟨contact (sg:=p.pivot d lt) (p.possible d lt.le) prev.1 prev.2 cell first
      (p.pivot d lt).killV,
    contact (sg:=p.pivot d lt) (p.possible d lt.le) prev.1 prev.2 cell last
      (p.pivot d lt).killW⟩
end GMP.Panels.Direction

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

variable {R : Type} {A C : Board R} {h : ℕ} {p : A.Path h}
  {name : Fin n → R} {V : Board (Fin n)}

/-- A single surviving direction was independent of each pivot
direction of its level, even if either pivot used an actual copy. -/
theorem spared (g : Board.Advance p C) (view : B.Restriction C name)
    (live : Vital B x) : Spared p (name x) (B.level x) := by
  induction live with
  | @leaf i zero source =>
    have low := (view.levels _).symm.trans zero
    have on := (view.source _).symm.trans source
    have available := g.old _ low on
    have a : A.level (name i) = 0 := g.levels ▸ low
    obtain ⟨lt,rt⟩ := g.unused _ low on
    obtain ⟨l,r,hl,hr,_⟩ := p.source
    rw [zero]
    exact ⟨⟨_,.leaf a l available hl lt⟩,⟨_,.leaf a r available hr rt⟩⟩
  | @up i j e _ ih =>
    have cell : C.A (name i) (name j) ≠ 0 := (view.table i j) ▸ e
    have level := B.adjacent i j e
    have li := (view.levels i).symm.trans level
    have bound : B.level j < h := li.ge.trans (g.height _)
    obtain ⟨left,right⟩ := g.permitted _ _ cell
    rw [level]
    exact spared_step ih bound ((g.action _ bound _ _ left right li (view.levels j).symm) ▸ cell)

theorem live_before (g : Board.Advance p C) (prev : V.Copies A name)
    (view : B.Restriction C name) (live : Vital B x) : Vital V x := by
  obtain ⟨_,_,r⟩ := prev.isolate (spared g view live).1.swap
  exact (Vital.of_route r.choose_spec).2

theorem live_of_previous (g : Board.Advance p C) (prev : V.Copies A name)
    (view : B.Restriction C name) (live : Vital B x) :
    ∀ r, (r = (p.pair (B.level x)).1 ∨ r = (p.pair (B.level x)).2) →
    ∃ y ∈ prev.siblings r, V.Possible x y := by
  intro r side
  have pick : A.Possible (name x) r := by
    rcases side with rfl|rfl
    · exact (spared g view live).1
    exact (spared g view live).2
  obtain ⟨y,h,t⟩ := prev.isolate pick.swap
  exact ⟨y,h,t.swap⟩
end GMP.Panels.Direction
