import NR15.Last.Bill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

theorem result (F : Type) [Field F] [DecidableEq F] : Service F := by
  intro δ hδ
  refine ⟨120,by norm_num,program F,?_⟩
  intro A s z P Q u G R a b _ h q v r
  let x : Request F := ((A,s,z),u)
  let n := ⌈budget x⌉₊
  have l : budget x ≤ n := Nat.le_ceil _
  have p := unit x
  have pn : 1 ≤ n := by exact_mod_cast p.trans l
  refine ⟨answer x,n,⟨rfl,pn,l⟩,correct A a b u,?_⟩
  have m : budget x ≤ 60*(R:ℝ)^(2:ℕ)*Real.sqrt (G+1) :=
    bound_fee h q (by rw [a.2,b.2];exact v) r
  have z' : (R:ℝ)^(2:ℕ) ≤ (R:ℝ)^(2+δ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r)
    push_cast;linarith
  calc
    (n:ℝ) ≤ budget x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    _ ≤ 120*(R:ℝ)^(2:ℕ)*Real.sqrt (G+1) := by linarith
    _ ≤ _ := by gcongr


end NR15.Last
