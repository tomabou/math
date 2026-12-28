import GMP.Panels.Decoder.Loop

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


def score (f u : Fin p → Bit) := ∑ i, f i * u i

theorem score_add (f u t : Fin p → Bit) : score f (u+t) = score f u + score f t := by
  simp [score,mul_add,sum_add_distrib]

structure Answer (f u : Fin p → Bit) : Prop where
  valid : ∃ c, P.Sol f c u
  nonzero : u ≠ 0
  orthogonal : score f u = 0

theorem homogeneous (kern : P.Kernel u) (on : u ≠ 0) (zero : score f u = 0) :
    P.Answer f u :=
  ⟨⟨0,fun i => by rw [kern i,zero_mul]⟩,on,zero⟩

def tweak (f u t : Fin p → Bit) :=
  if score f t = 0 then t else t + u

theorem compensated (off : score f u ≠ 0) (t : Fin p → Bit) : score f (tweak f u t) = 0 := by
  rw [tweak]
  split
  · assumption
  next e =>
    rw [score_add,nowhere _ e,nowhere _ off,add_same_zero]

variable {F : Forest P.D} {s : Store}

theorem two (l : P.Generator F x u) (r : P.Generator F y t)
    (off : score f u ≠ 0) (ne : x ≠ y) : P.Answer f (tweak f u t) := by
  refine P.homogeneous ?_ ?_ (compensated off _)
  · rw [tweak]
    split
    · exact r.homogeneous
    exact P.together r.homogeneous l.homogeneous
  intro zero
  rw [tweak] at zero
  split at zero
  · exact r.nonzero zero
  have eq := P.marker_add t u y
  simp [zero,l.exactAt _ r.active,r.exactAt _ r.active,P.marker_zero,one,ne] at eq


end Fragment
end GMP.Panels.Decoder

