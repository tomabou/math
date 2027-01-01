import FastLDMI.Audit.Signed.Restoration
import FastLDMI.Numeric.Entry.Code.Bound

/-!
# The two concrete price initialization programs

The first program uses a fixed multiplication by two and exact integer
division by two. The second uses only indexing, signs and sums or
differences. The estimates apply to every execution of their original
expression interpreters.
-/
open LDMI Finset Sum
namespace FastLDMI.Audit.Signed
open Numeric Numeric.Entry Numeric.Entry.Code

variable {T V I K : Type} {A B C : ℤ} {m i n t : ℕ}

theorem sign {l : ℤ} {c : I → ℤ} (e : |l| ≤ B) (p : Box c B) :
    |1+l| ≤ B+1 ∧ 2*(1+l) = (1+l)+(1+l) ∧
    (∀ j, |c j / 2| ≤ B) ∧
    Box (Sign.assign (V:=V) (T:=T) l c) (2*(B+1)) := by
  have q := abs_le.mp e
  have h (j : I) : |c j / 2| ≤ B := by
    have u := abs_le.mp (p j)
    exact abs_le.mpr (by constructor <;> omega)
  refine ⟨abs_le.mpr (by constructor <;> omega),two_mul _,h,?_⟩
  rintro ((_ | _)|(j|j))
  · change |(0:ℤ)| ≤ _;rw [abs_zero];omega
  · change |2*(1+l)| ≤ _;exact abs_le.mpr (by constructor <;> omega)
  · exact (h j).trans (by omega)
  exact (h j).trans (by omega)

variable [Field K]

theorem first {h : 0 < m} {x : First.Input i K}
    {S : Initial (Fin (width m i)) (Fin m) (Fin i) K}
    (e : (First.program K i h).run x S t) (u : 0 < n) (z : width m i ≤ n)
    (q : |x.2.1| ≤ B) (p : Box x.2.2 B) :
    t ≤ 50000*n^2 ∧ Box S.prices (2*(B+1)) := by
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨First.time K h u z x,?_⟩
  unfold First.result
  apply rename
  exact (sign (V:=Fin m) (T:=Fin (2*i)) q p).2.2.2

theorem carry {x : Carry.Input m i K}
    {S : Initial (Fin (width m i)) (Fin m) (Fin i) K}
    (e : (Carry.program K m i).run x S t) (u : 0 < n) (z : width m i ≤ n)
    (b : 0 ≤ A) (c : 0 ≤ C) (q : Box x.1.q B)
    (g : ∀ j, (extent x.1.tree j:ℤ) ≤ A) (p : Box x.2.2 C) :
    t ≤ 50000*n^2 ∧ Box S.prices (C+(A+B)) ∧
      Box (difference (Carry.support x) x.1.prices x.2.2) (C+2*(A+B)) := by
  obtain ⟨rfl,rfl⟩ := e
  have old := canopy b q g
  refine ⟨Carry.time K u z x,?_,difference_box _ old p⟩
  unfold Carry.result
  apply rename
  exact restore_box _ old p c

end FastLDMI.Audit.Signed
