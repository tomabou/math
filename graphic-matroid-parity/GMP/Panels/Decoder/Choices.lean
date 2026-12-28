import GMP.Panels.Decoder.Lonely

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable {F : Forest P.D} {s : Store}

def choose (f u t : Fin p → Bit) := if score f u = 0 then u else tweak f u t

theorem no_choice (R : Rep F s) (none : ∀ i, ¬P.eligible F i) (answer : P.Answer f u)
    (baseline : P.Sol f 1 u → P.Sol f 1 g) : P.Answer f g := by
  obtain ⟨c,sol⟩ := answer.valid
  have yes : c = 1 := by
    apply nowhere
    intro no
    have ker : P.Kernel u := by intro i; rw [sol i,no,zero_mul]
    exact answer.nonzero (P.determined R ker (fun i a => (none i a).elim))
  subst c
  have eq := P.coincides R sol (baseline sol) (fun i a => (none i a).elim)
  exact eq ▸ answer

theorem one_choice (R : Rep F s) (gen : P.Generator F x t)
    (only : ∀ i, P.eligible F i → i = x)
    (answer : P.Answer f u) (baseline : P.Sol f 1 u → P.Sol f 1 g) :
    P.Answer f (choose f t g) := by
  rw [choose]
  split
  · next z => exact P.homogeneous gen.homogeneous gen.nonzero z
  next off =>
    have eq := P.fallback answer (fun _ => P.lonely R gen only off)
      (fun z => P.adjust off gen.homogeneous (baseline z)) (compensated off g)
    exact eq ▸ answer

theorem several (f : Fin p → Bit) (l : P.Generator F x u) (r : P.Generator F y t)
    (ne : x ≠ y) : P.Answer f (choose f u t) := by
  rw [choose]
  split
  · next z => exact P.homogeneous l.homogeneous l.nonzero z
  next off => exact P.two l r off ne


end Fragment
end GMP.Panels.Decoder

