import WLMI.ThreadBits.Literals

/-! # Threaded linear maps and the one-sided elementary product -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.Twin (tree Value instruction)
open WLMI.History WLMI.Model WLMI.Height WLMI.ProductBits
open WLMI.PivotBits.TraceCheck (plain cat)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {k m n a b d q : ℕ} {x : V} {h t : Twin.Tree}

def inputs (X : Tab K m k) (Y : Tab K k n) : V := .prod (C.matrix X) (C.matrix Y)

def Charged (q : ℕ) (p : MM.Product K m n k d) (X : Tab K m k) (Y : Tab K k n) :=
  C.safe q (tree p.program) (inputs C X Y)

macro "threadOut " c:ident : tactic => `(tactic|
  simp only [Build.proj₁,Build.proj₂,Build.pair,Build.seq,Build.atom,Build.read,
    tree,instruction,Machine.out_pair $c,Machine.out_seq $c,Machine.out_read $c,
    Machine.out_fst $c,Machine.out_snd $c,Machine.out_copy $c,Value.fst,Value.snd,Value.natural])
theorem weighted (P : MM.Coeff a b d)
    (hh : plain h = true) (ht : plain t = true) :
    C.safe (Fixed.weight P)
      (.seq (.pair (.seq h (tree (MM.coeffCode (K:=K) P).program)) t) (.atom .kmul)) x := by
  apply C.times
  · exact cat hh (lookup C P).1
  · exact C.free ht
  · rw [C.out_seq]
    exact (lookup C P).small _

theorem encode (P : MM.Coeff a b d) (m n : ℕ) (x : V) :
    C.safe (Fixed.weight P) (tree (MM.encode (K:=K) (m:=m) (n:=n) P).program) x := by
  apply C.table; intro i
  apply C.table; intro j
  apply C.sigma; intro u
  apply C.sigma; intro v
  apply weighted C P <;> rfl

theorem decode (P : MM.Coeff a b d) (m n : ℕ) (x : V) :
    C.safe (Fixed.weight P) (tree (MM.decode (K:=K) (m:=m) (n:=n) P).program) x := by
  apply C.table; intro i
  apply C.table; intro j
  apply C.sigma; intro u
  apply weighted C P <;> rfl

theorem elementary {X : Tab K m k} {Y : Tab K k n}
    (hc : Table C.g (Matrix.of X) q ∨ Table C.g (Matrix.of Y) q) :
    Charged C q (MM.elementary (K:=K)) X Y := by
  unfold Charged inputs
  apply C.table; intro i
  apply C.table; intro j
  apply C.sigma; intro l
  rcases hc with h|h
  · apply C.times
    · rfl
    · exact C.free rfl
    · threadOut C
      exact C.cells h i l
  · apply C.times_right
    · exact C.free rfl
    · exact C.free rfl
    · threadOut C
      exact C.cells h l j

end WLMI.ThreadBits.Product
