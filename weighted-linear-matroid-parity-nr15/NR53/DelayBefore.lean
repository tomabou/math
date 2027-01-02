import NR53.DelayLoop

/-! Ordinary code can prepare a paced computation without affecting its read reserve. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

variable {a : I → X} {b : I → Y} {c : I → Z} {Q P : I → ℕ} {T U : I → ℝ}

theorem Paid.into (p : Paid F a b T) (w : Paced F b c T Q) :
    Paced F a c T Q := (p.paced Q).seq w

theorem Paid.alongside (p : Paid F a b T) (w : Paced F a c T Q) :
    Paced F a (fun i => (b i,c i)) T Q := (p.paced Q).pair w

end NR53
