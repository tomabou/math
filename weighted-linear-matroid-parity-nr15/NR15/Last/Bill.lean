import NR15.Last.Program

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

open Real

theorem mass (h : u ≤ R) (v : s.1 ≤ R) (r : 1 ≤ R) :
    calls s u * (2*(u+1)) ≤ 6*R := by
  unfold calls
  rw [mul_left_comm,add_mul,one_mul]
  have := Nat.div_mul_le_self s.1 (u+1)
  omega

theorem scale (x : ℝ) (h : 0 < x) : x ^ (5/2-(1:ℝ)) = x * √x := by
  rw [sqrt_eq_rpow,show (5:ℝ)/2-1 = 1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one]

theorem bound_fee (h : u ≤ G) (q : G ≤ R) (v : s.1+z.1 ≤ R) (r : 1 ≤ R) :
    (calls s u:ℝ)*cost z u ≤ 60*(R:ℝ)^(2:ℕ)*√(G+1) := by
  let n := 2*(u+1)
  have hn : 0 < n := by unfold n;omega
  have b : (calls s u:ℝ)*n ≤ 6*R := by exact_mod_cast mass (h.trans q) (by omega : s.1 ≤ R) r
  have l : (↑(z.1+n):ℝ) ≤ 5*R := by
    exact_mod_cast (show z.1+n ≤ 5*R by unfold n;omega)
  have e : (n:ℝ) ≤ 4*((G:ℝ)+1) := by
    exact_mod_cast (show n ≤ 4*(G+1) by unfold n;omega)
  have p : √(n:ℝ) ≤ 2*√(G+1) := by
    apply (sqrt_le_sqrt e).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    gcongr; rw [Real.sqrt_le_iff]; norm_num
  change (calls s u:ℝ) * ((n:ℝ)^(5/2-(1:ℝ)) * ↑(z.1+n)) ≤ _
  rw [scale _ (by positivity)]
  calc
    _ = ((calls s u:ℝ) * n) * √n * ↑(z.1+n) := by ring
    _ ≤ 6*R * (2*√(G+1)) * (5*R) := by gcongr
    _ = _ := by ring

theorem unit (x : Request F) : 1 ≤ budget x :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ calls x.1.2.1 x.2
    from Nat.succ_pos _)) (one _ _)


end NR15.Last
