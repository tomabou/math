import NR53.EchoGrid
import NR53.TravelSpec

/-! The complete two-sided test follows from the scalar equations whenever all modified directions are on the column side. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}

namespace Along
variable (h : Along R x w b)

/-! A visible stage with no row corrections always passes the separate column tests. -/
section

include h

theorem columns (q : b = g.stage) (i : Fin n) (p : g.coeff i ≠ 0) :
    side (small n x.1.2) (b.pin i) = side (small n x.1.2) i := by
  obtain ⟨a,v⟩ := Echo.nonzero g i p
  obtain ⟨_,d⟩ := h.ok.mono
  apply g.parallel h.ok.color Bool.not_not d i
  rw [q,← Echo.line_eq,Echo.line]
  simpa [axis,v] using p

end

end Along

/-! A separate deadline for each column, measured before or after its proposed correction. The old price is used in both cases. -/
section
variable {y : Drive F} {t a m : ℕ} {u : Mem F}

def entry (x : Data F) (i j : ℕ) (a : F) :=
  edge x j i - a * edge x j (x.2.1 i)

/-! A positive uncorrected deadline certifies all the zero-coefficient equations without re-reading a column. -/
section
variable (d : OnRoot R y) (s : Speeds w b) (r : Arrives b (startHubs R y))

section

include d s r

theorem aligned : Along (startHubs R y) (litData y) w b :=
  ⟨d.lit,s,r.was⟩

end

/-! Previously certified columns return a zero shear. Failing a fresh test at an unchanged stage implies an actual row correction. -/
section

include d s r
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}

abbrev Reply (F : Type) := Mem (Bool × F)

end

/-! Every field used after a successful local test agrees with the simultaneous static search, including the label of a dormant part. -/
section

include d s r
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}

structure Reads (y : Drive F) (w : Motion) (l : Reply F) : Prop where
  cap : y.1.1.1.2 ≤ y.1.1.1.1
  speed : ∀ i < y.1.1.1.1, rateAt (rootMap y) i = (w i).2
  flag : ∀ i < y.1.1.1.1, wideAt (rootMap y) i = (w i).1
  mark : ∀ i < y.1.1.1.1, markAt (rootMap y) i = y.1.1.2.1 i
  fact : ∀ i < y.1.1.1.1, factorAt (rootMap y) i = (l i).2
  rows : ∀ i < y.1.1.1.2, (l i).2 = 0

omit d s r in
theorem named [Fintype H] (h : InputOK R x) :
    ∃ (A : R.Resolution) (v : Guide A),
      Shows (guided x) v ∧ Prefer v ∧ A.Visible ∧ ∀ i, v.point i = v.stage.pin i := by
  obtain ⟨A,t,c,p,a⟩ := ranked h
  refine ⟨A,c.picked h,c.show_new h,c.prefer h p,a,fun i => ?_⟩
  simp only [Guide.stage,Guide.who,Guide.point,Shows.picked]
  split <;> rfl

end

end

end

end NR53.Front.EchoCheck
