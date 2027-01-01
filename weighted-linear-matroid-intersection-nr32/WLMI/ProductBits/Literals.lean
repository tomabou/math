import WLMI.Algebra.Padding
import WLMI.PivotBits.Affine

/-! # Fixed integer coefficients including their generation and lookup -/
noncomputable section
namespace WLMI.ProductBits.Fixed
open WLMI.Height WLMI.PivotBits WLMI.MM Finset
variable {K : Type} [Field K] {a b c d B : ℕ} {g : Gauge K}

def weight (P : Coeff a b d) :=
  ∑ i : Address a b d, (P i.1 i.2).natAbs

def size (F : Formula a b c d) := weight F.P + weight F.Q + weight F.R + 1

def Literal (B : ℕ) (x : K) := ∃ z : ℤ, z.natAbs ≤ B ∧ x = (z:K)

theorem weight_le (P : Coeff a b d) (i : Fin d) (j : Fin a × Fin b) :
    (P i j).natAbs ≤ weight P :=
  Finset.single_le_sum (f:=fun s : Address a b d => (P s.1 s.2).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))

theorem literal {P : Coeff a b d} (hp : weight P ≤ B) (i : Fin d) (j : Fin a × Fin b) :
    Literal B (P i j : K) :=
  ⟨_,(weight_le P i j).trans hp,rfl⟩

theorem nat_short (g : Gauge K) (n : ℕ) : g.short n (n:K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact g.zero _
  | succ n ih => rw [Nat.cast_succ]; exact g.plus ih (g.mono (Nat.zero_le _) g.one)

theorem int_short (g : Gauge K) (z : ℤ) : g.short z.natAbs (z:K) := by
  cases z with
  | ofNat n => simpa using nat_short g n
  | negSucc n => simpa using g.neg (nat_short g (n+1))

theorem pool (g : Gauge K) (B : ℕ) : Joint g (Literal B) B := by
  refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [one_mul]; exact g.mono hz (int_short g _)

/-- The partial literal made by adding one repeatedly, before the optional
change of sign. -/
theorem partial_literal {P : Coeff a b d} (hp : weight P ≤ B) (i : Address a b d)
    {n : ℕ} (h : n ≤ (P i.1 i.2).natAbs) : Literal B (n:K) :=
  ⟨(n:ℤ),by simpa using h.trans ((weight_le P i.1 i.2).trans hp),by simp⟩

theorem test_eq (i j : Address a b d) (v : K) :
    ctest i v j = if j = i then v else 0 := by
  simp [ctest,Prod.ext_iff,ite_and]

/-- Every suffix of the lookup list, and in fact every duplicate-free
sublist, returns either the single requested constant or zero. -/
theorem lookup {P : Coeff a b d} (hp : weight P ≤ B) (j : Address a b d)
    {xs : List (Address a b d)} (h : xs.Nodup) :
    Literal B ((xs.map fun i => ctest i (P i.1 i.2:K) j).sum) := by
  rw [← List.sum_toFinset _ h]
  simp only [test_eq,Finset.sum_ite_eq]
  split
  · exact literal hp _ _
  · exact ⟨0,by simp,by simp⟩

end WLMI.ProductBits.Fixed
