import NR53.PinGuide
import NR53.EchoRate

/-! Read the visibility certificate of the same deterministic scan, including its pivot preference. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}

theorem ranked [Fintype H] (d : InputOK R x) :
    ∃ E : R.Resolution, ∃ g : Guide E, Shows (steer x) g ∧ Prefer g ∧ E.Visible := by
  obtain ⟨E,w⟩ := R.visible_resolution
  by_cases e : 0 < n
  · obtain ⟨s,h,p⟩ := trajectory d E e
    have u := h.sealed_result (cover e)
    have z : duration n (small n x.1.2).card = count x := by
      rw [duration,count,small_card d.bound,d.length]
    rw [z] at u
    have m := (first_pref (E := E) d (s := s 0) (p 0)).trajectory h (count x)
    have y := p (count x)
    exact ⟨E,u.guide w,⟨y.marks d u w,y.flags d u w,y.speeds d u w,y.factors d u w⟩,m.guide u w,w⟩
  obtain ⟨C,g,t⟩ := steered d
  have j (k : H) : False := e (lt_of_le_of_lt (Nat.zero_le _) (R.hub k).isLt)
  exact ⟨C,g,t,fun k => (j k).elim,fun k => (j k).elim⟩

/-! The row side is tested against one physical column at a time. The final scalar equation is the source contact. -/
section
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}

section

abbrev Motion := Mem (Bool × ℤ)

def tap (z : MapData F) (n : ℕ) : Motion :=
  tab (false,0) n (fun i => (wideAt z i,rateAt z i))

structure Speeds (w : Motion) (b : Stage (Fin n)) : Prop where
  hot : ∀ i, (w i.val).1 = true ↔ b.level i = 2
  vel : ∀ i, (w i.val).2 = rate b i

structure Along (R : Hubs D H) (x : Data F) (w : Motion) (b : Stage (Fin n)) : Prop where
  ok : InputOK R x
  motion : Speeds w b
  was : ∀ i, b.pin i = R.hub (R.ofAxis i)

theorem cached (c : Shows z g) : Speeds (tap z n) g.stage where
  hot i := by rw [tap,tab_in _ _ i.isLt];exact (c.full _).trans (g.hot _).symm
  vel i := by rw [tap,tab_in _ _ i.isLt];exact (c.speed _).trans (g.speed _)

namespace Along
variable (h : Along R x w b)
include h

end Along

end

end

end NR53.Front.EchoCheck
