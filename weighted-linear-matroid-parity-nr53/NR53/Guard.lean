import NR53.Budget

/-! A bounded loop that stops as soon as its test fails. This is a
derived program in the original language. In particular the remaining
fuel does not translate into extra evaluations of the body. -/
set_option autoImplicit false
namespace NR53.Guard
variable {F X : Type} [Field F] [DecidableEq F]

def start (p : Code F X Bool) : Code F (X × ℕ) (ℕ × X) :=
  .pair (.seq .fst (.branch p (.num 1) (.num 0))) .fst

def again (b : Code F X X) : Code F (((X × ℕ) × ℕ) × X) X := .seq .snd b

def code (p : Code F X Bool) (b : Code F X X) : Code F (X × ℕ) X :=
  .divide .id (start p) (again b) .snd .snd

variable (p : Code F X Bool) (b : Code F X X) (x : X) (n : ℕ)

theorem zero : (code p b).run (x,0) = (x,1) := rfl

theorem stop (h : (p.run x).1 = false) :
    (code p b).run (x,n+1) = (x,(p.run x).2+5) := by
  simp [code,start,Code.run,descend,h,iterations]
  omega

theorem go (h : (p.run x).1 = true) :
    (code p b).run (x,n+1) =
      let y := (code p b).run ((b.run x).1,n)
      (y.1,(p.run x).2+(b.run x).2+7+y.2) := by
  simp [code,start,again,Code.run,descend,h,iterations]
  omega

end NR53.Guard
