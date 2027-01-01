import FastLDMI.Repair.Root
import FastLDMI.Distance.Profile

/-! # Compatibility of the root comparison with distance labels -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor.PivotAt
open Polar Bundle
noncomputable section
variable {V K I : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {L M : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {g : V → I} {f : I → I → ℤ}
  (a : PivotAt P Q x.q D) (u : Surface P All x L) (w : Assembled P Q D x y L M)

include a u w

theorem weighted (d : V → ℤ) (k : ∀ i j, x.m i = x.m j → d i = d j)
    (l : Respects (-x.q+d) (x.q+d) x.B) : Respects (-y.q+d) (y.q+d) y.B := by
  have c := Overlay.isos a.toSwitch u w.copies (Span.all V) (a.attained u)
  have h := screens_horizontal a.pivot a.old (u.unit (Span.all V))
    (w.overlay.unit u w.copies (Span.all V)) (a.up u w).rel.coord
  exact tilt_merge (w.overlay.between (Span.all V)) (u.skew (Span.all V) a.old)
    c (a.filtered u w) h (a.total u w) (fun i j v => k i j (name_eq.mp v))
    (u.allowed (Span.all V)) l

theorem placed (j : Placed g f x) (self : ∀ z, f z z = 0)
    (triangle : ∀ i j k, f i k ≤ f i j + f j k) : Placed g f y.toBed := by
  constructor
  · intro i
    have p := (w.overlay.same _ _ trivial trivial).mp (w.overlay.fixed i trivial)
    exact (j.fixed _).symm.trans ((congrArg g p).trans (j.fixed _))
  intro i k n
  let d := fun t => f (g t) (g k)
  have b : ∀ i j, x.m i = x.m j → d i = d j :=
    fun i t e => by unfold d; rw [← j.fixed i,e,j.fixed]
  have l : Respects (-x.q+d) (x.q+d) x.B := by
    intro p q t
    have := triangle (g p) (g q) (g k)
    have := j.price t
    simp only [Pi.neg_apply,Pi.add_apply,d]; omega
  have e := (a.weighted u w d b l) n
  simp only [Pi.neg_apply,Pi.add_apply,d,self] at e
  change _ ≤ y.q i + y.q k
  omega

end
end FastLDMI.Arbor.PivotAt
