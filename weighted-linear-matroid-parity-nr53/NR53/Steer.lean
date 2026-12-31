import NR53.Interval
import NR53.FrontTrace

/-! Reading group, signed velocity, and elementary column correction
from a completed scan. No search in the abstract space is executed. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}

abbrev MapData (F : Type) := Data F × Desk F
def steer (x : Data F) : MapData F := (x,scanAll x)
def markAt (z : MapData F) (i : ℕ) := (lookup z.1 z.2 i).1.1
def wideAt (z : MapData F) (i : ℕ) := (lookup z.1 z.2 i).1.2.2
def rateAt (z : MapData F) (i : ℕ) : ℤ :=
  if (lookup z.1 z.2 i).1.2.1 = 0 then 0
  else if wideAt z i then (if i = markAt z i then 1 else -1)
  else if i = z.1.2.1 i then -1 else 1

def factorAt (z : MapData F) (i : ℕ) : F :=
  if wideAt z i then
    if i = markAt z i then 0 else
      read z.1 (lookup z.1 z.2 i) i / read z.1 (lookup z.1 z.2 i) (markAt z i)
  else 0

structure Shows (z : MapData F) (g : Guide E) : Prop where
  pin : ∀ i : Fin n, markAt z i.val = (g.point i).val
  full : ∀ i : Fin n, wideAt z i.val = true ↔ E.full (R.ofAxis i)
  speed : ∀ i : Fin n, rateAt z i.val = g.velocity i
  value : ∀ i : Fin n, factorAt z i.val = g.coeff i

namespace Presents
variable [Fintype H] (d : InputOK R x) (y : Presents R x a s) (h : Sealed E s.rooms s.list)
  (w : E.Visible)
include d y h w

omit [DecidableEq F] in
theorem marks (i : Fin n) :
    markAt (x,a) i = ((h.guide w).point i).val := (y.get d i).pin

omit [DecidableEq F] in
theorem flags (i : Fin n) : wideAt (x,a) i = true ↔ E.full (R.ofAxis i) :=
  (y.get d i).wide.trans (h.status w)

omit [DecidableEq F] in
theorem speeds (i : Fin n) : rateAt (x,a) i = (h.guide w).velocity i := by
  have t : (lookup x a i).1.2.1 = 0 ↔ E.dark (R.ofAxis i) := by
    rw [(y.get d i).time,← not_iff_not]
    simpa [Cell.live,Nat.pos_iff_ne_zero] using
      (h.awake (k := R.ofAxis i) w)
  by_cases n : E.dark (R.ofAxis i)
  · exact (ite_eq_left (t.mpr n)).trans (((h.guide w).waits _).mpr n).symm
  by_cases b : E.full (R.ofAxis i)
  · simp [rateAt,t,n,(flags d y h w i).mpr b,marks d y h w,Guide.velocity,
      Guide.active,b,Fin.val_inj]
  · have v : wideAt (x,a) i = false := by simpa using mt (flags d y h w i).mp b
    simp [rateAt,t,n,v,Guide.velocity,Guide.active,b,d.hub,Fin.val_inj]

omit [DecidableEq F] in
theorem factors (i : Fin n) : factorAt (x,a) i = (h.guide w).coeff i := by
  by_cases b : E.full (R.ofAxis i)
  · simp only [factorAt,(flags d y h w i).mpr b,↓reduceIte,marks d y h w,Fin.val_inj,
      Guide.coeff,b,true_and]
    split
    next e => exact (ite_eq_right (not_ne_iff.mpr e)).symm
    · have m := h.board.touched _ ((h.status w).mpr b)
      obtain ⟨c,p,q⟩ := h.scale m b
      have v := congrFun q i
      have r := congrFun q (s.rooms (R.ofAxis i)).pin
      have l : R.leader s.rooms (R.ofAxis (s.rooms (R.ofAxis i)).pin) =
          R.leader s.rooms (R.ofAxis i) :=
        congrArg (fun t : Cell F (Fin n) => R.ofAxis t.pin) (h.board.anchor (R.ofAxis i))
      simp only [Hubs.line,slice,Function.comp_apply,l,↓reduceIte,Pi.smul_apply,smul_eq_mul]
        at v r
      rw [(y.get d i).line,(y.get d i).line]
      change (s.rooms (R.ofAxis i)).entry i /
          (s.rooms (R.ofAxis i)).entry (s.rooms (R.ofAxis i)).pin =
        E.row (R.ofAxis i) i / E.row (R.ofAxis i) (s.rooms (R.ofAxis i)).pin
      rw [v,r,mul_div_mul_left _ _ p]
  · have v : wideAt (x,a) i = false := by simpa using mt (flags d y h w i).mp b
    simp [factorAt,v,Guide.coeff,b]

end Presents

theorem steered [Fintype H] (d : InputOK R x) :
    ∃ E : R.Resolution, ∃ g : Guide E, Shows (steer x) g := by
  obtain ⟨E,w⟩ := R.visible_resolution
  obtain ⟨s,y,h⟩ := sealed_scan d E
  exact ⟨E,h.guide w,y.marks d h w,y.flags d h w,y.speeds d h w,y.factors d h w⟩

end NR53.Front
