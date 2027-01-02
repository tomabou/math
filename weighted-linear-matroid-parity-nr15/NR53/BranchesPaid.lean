import NR53.PaidSplit

/-! A condition may be recorded as a flag in the current state. -/
set_option autoImplicit false
namespace NR53
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Paid.split {x : I → X} {y : I → Y} {p : I → Bool}
    (h : Budget T) (g : Paid F x p T)
    (a : Paid F (fun i : {i // p i = true} => x i) (fun i => y i) (fun i => T i))
    (b : Paid F (fun i : {i // p i ≠ true} => x i) (fun i => y i) (fun i => T i)) :
    Paid F x y T := Paid.test (p := fun i => p i = true) h (g.congr (by simp)) a b

end NR53
