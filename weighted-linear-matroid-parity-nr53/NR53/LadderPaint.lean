import NR53.LadderComplete
import NR53.ProjectPlace

/-! Every intermediate vector and every final entry has the side and the price of its leading coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}

theorem track_side (d : Delayed.Chain w.afterHubs L w.fixedOld
    (Delayed.Desk.init w.afterHubs) u b) : Colored w.dye u.M u.L := by
  obtain ⟨_,h⟩ := w.next.root.lit.mono
  exact d.color (color_start ..) w.next.root.lit.color Bool.not_not h

theorem track_price (d : Delayed.Chain w.afterHubs L w.fixedOld
    (Delayed.Desk.init w.afterHubs) u b) : Colored w.price u.M u.L := by
  rw [← w.priced]
  exact d.color (color_start ..) w.next.root.scene.grade neg_neg w.next.root.scene.mono

theorem placed_at (d : Delayed.Chain w.afterHubs L w.fixedOld
    (Delayed.Desk.init w.afterHubs) u b) (h : u.L.used i) : w.Placed i (u.L.v i) :=
  ⟨(w.track_side d).posted _ h,(w.track_price d).posted _ h⟩

theorem placed_try (d : Delayed.Chain w.afterHubs L w.fixedOld
    (Delayed.Desk.init w.afterHubs) u b) (i : Fin n) :
    w.Placed i (w.afterHubs.ray u.M i) :=
  ⟨(w.track_side d).direction _ i,(w.track_price d).direction _ i⟩

end Look
end NR53.Front
