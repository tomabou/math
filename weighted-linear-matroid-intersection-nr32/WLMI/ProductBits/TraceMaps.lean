import WLMI.ProductBits.TraceLiterals
import WLMI.ProductBits.TraceFolds

/-!
# Nonlinear instruction charges for both linear maps and the dot product

Every matrix value is arbitrary in the two linear maps. For the elementary
kernel a size bound on either one of its two input tables suffices.
-/
noncomputable section
namespace WLMI.ProductBits.Ordinary
open WLMI.Twin (tree)
open WLMI.History WLMI.Model WLMI.BodyHeight
open WLMI.PivotBits.TraceCheck
variable {k m n a b d q : ℕ} {x : V} {h t : Twin.Tree}

theorem weighted (P : MM.Coeff a b d)
    (hh : plain h = true) (ht : plain t = true) :
    OK (Fixed.weight P)
      (.seq (.pair (.seq h (tree (MM.coeffCode (K:=ℚ) P).program)) t) (.atom .kmul)) x := by
  apply times
  · exact cat hh (lookup P).1
  · exact free ht
  · rw [out_seq]
    exact (lookup P).small _

theorem encode (P : MM.Coeff a b d) (m n : ℕ) (x : V) :
    OK (Fixed.weight P) (tree (MM.encode (K:=ℚ) (m:=m) (n:=n) P).program) x := by
  apply table; intro i
  apply table; intro j
  apply sigma; intro u
  apply sigma; intro v
  apply weighted P <;> rfl

theorem decode (P : MM.Coeff a b d) (m n : ℕ) (x : V) :
    OK (Fixed.weight P) (tree (MM.decode (K:=ℚ) (m:=m) (n:=n) P).program) x := by
  apply table; intro i
  apply table; intro j
  apply sigma; intro u
  apply weighted P <;> rfl

theorem elementary (m n k : ℕ) (hc : Cells q x.fst ∨ Cells q x.snd) :
    OK q (tree (MM.elementary (K:=ℚ) (m:=m) (n:=n) (k:=k)).program) x := by
  apply table; intro i
  apply table; intro j
  apply sigma; intro l
  rcases hc with h|h
  · apply times
    · rfl
    · exact free rfl
    · apply cell
      simplifyOut
      exact h
  · apply times_right
    · exact free rfl
    · exact free rfl
    · apply cell
      simplifyOut
      exact h

end WLMI.ProductBits.Ordinary
