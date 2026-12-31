import NR53.Dense

/-! A supported generalized inverse in the cost of a constant number
of products. The chosen row and column sets are implicit in the result. -/
set_option autoImplicit false
namespace NR53.Elim
open Matrix
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {s : ℝ} {a : I → X} {n t : I → ℕ} {A : I → Grid F}

def carryId (n : ℕ) (A : Grid F) := rectangle n n (fun i j => A i (n+j))

def sideInverse (n : ℕ) (X : Grid F) :=
  let A := rowOps n n X
  mm n (pins F n A.1) (carryId n A.2)

def crossInverse (n : ℕ) (X : Grid F) :=
  mm n (mm n (sideInverse n X) X) (tr n (sideInverse n (tr n X)))

theorem side_spec (n : ℕ) (X : Grid F) :
    LeftRows (block n n X) (block n n (sideInverse n X)) := by
  simp only [sideInverse,block_mm,carryId,block_rect]
  exact left_rows n X

theorem cross_spec (n : ℕ) (X : Grid F) :
    CrossInverse (block n n X) (block n n (crossInverse n X)) := by
  have b := side_spec n (tr n X)
  rw [block_tr] at b
  simp only [crossInverse,block_mm,block_tr]
  exact (side_spec n X).combine b

theorem paid_side (h : Dense F s n t) (size : Paid F a n (bill s n t))
    (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => sideInverse (n i) (A i)) (bill s n t) := by
  have R := h.factor size mat
  have v := Fixed.var (F := F) (X := ℕ × Table F)
  have z := Fixed.var (F := F) (X := ((ℕ × Table F) × ℕ) × ℕ)
  have arg := size.pair R
  have p := arg.seq (v.fst.payRect v.fst
    (Fixed.by_test (z.fst.snd.eq (z.fst.fst.snd.fst.get z.snd)) (.lit 1) (.lit 0))
    _ h.budget h.square)
  have u := arg.seq (v.fst.payRect v.fst
    ((z.fst.fst.snd.snd.get z.fst.snd).get (z.fst.fst.fst.inc z.snd)) _ h.budget h.square)
  exact h.product size p u

theorem paid_cross (h : Dense F s n t) (size : Paid F a n (bill s n t))
    (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => crossInverse (n i) (A i)) (bill s n t) :=
  h.product size (h.product size (paid_side h size mat) mat)
    (h.turn size (paid_side h size (h.turn size mat)))

end NR53.Elim
