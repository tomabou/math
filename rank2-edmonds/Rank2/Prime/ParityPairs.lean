import Rank2.Prime.ParityAlt

/-! The two-address operations. A selected label contributes no dummy block. An
omitted label contributes the fixed alternating two-by-two block. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}

abbrev Pair (I : Type) := I × Fin 2
abbrev Panel (I K : Type) := Matrix (Pair I) (Pair I) K

def cell (z : K) (i j : Fin 2) : K :=
  if i = j then 0 else if i = 0 then z else -z

def skew (x : I → K) : Panel I K :=
  Matrix.of fun i j => if i.1 = j.1 then cell (x i.1) i.2 j.2 else 0

def switch (s : I → Bool) (i : I) : K := if s i then 1 else 0

def dummy (s : I → Bool) : Panel I K := skew (fun i => if s i then 0 else 1)

def active (s : I → Bool) : Panel I K :=
  Matrix.diagonal fun i => switch s i.1

def dyad (s : I → Bool) (c : I → K) (i : Pair I) : K :=
  if s i.1 then 1 else if i.2 = 0 then c i.1 else 1

def tilt (s : I → Bool) (c : I → K) : Panel I K :=
  Matrix.diagonal (dyad s c)

variable [Fintype I]

theorem skew_vec (x : I → K) (v : Pair I → K) (i : I) (k : Fin 2) :
    (skew x *ᵥ v) (i,k) = if k = 0 then x i * v (i,1) else -x i * v (i,0) := by
  change ∑ j : I × Fin 2, skew x (i,k) j * v j = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · fin_cases k <;> simp [skew,cell,Fin.sum_univ_two]
  · intro j _ hj
    simp [skew,Ne.symm hj]

theorem skew_alt (x : I → K) : Alt (skew x) := by
  intro v
  rw [dotProduct,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Fin.sum_univ_two,skew_vec]
  ring

theorem dummy_alt (s : I → Bool) : Alt (dummy s : Panel I K) := skew_alt _

omit [Fintype I] in
theorem tilt_transpose (s : I → Bool) (c : I → K) : (tilt s c)ᵀ = tilt s c := by
  rw [tilt,Matrix.diagonal_transpose]

theorem dummy_square (s : I → Bool) :
    (dummy s : Panel I K) * -dummy s = 1 - active s := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hij : i = j
    · subst j
      cases h : s i <;> fin_cases k <;> fin_cases l <;>
        simp [dummy,skew,cell,Fin.sum_univ_two,active,switch,h]
    · simp [dummy,skew,active,hij]
  · intro a _ ha
    simp [dummy,skew,Ne.symm ha]

theorem tilt_cancel (s : I → Bool) (c : I → K) :
    tilt s c * (-dummy s) * (tilt s c)ᵀ =
      -skew c + skew (fun i => if s i then c i else 0) := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  rw [tilt_transpose,tilt,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    cases h : s i <;> fin_cases k <;> fin_cases l <;>
      simp [dummy,skew,cell,dyad,h]
  · simp [dummy,skew,hij]

def packet (H : Panel I K) (s : I → Bool) (c : I → K) :=
  dummy s + (tilt s c)ᵀ * H * tilt s c

theorem packet_at (H : Panel I K) (s : I → Bool) (c : I → K) (i j : Pair I) :
    packet H s c i j = dummy s i j + dyad s c i * H i j * dyad s c j := by
  rw [packet,tilt_transpose,tilt,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]

end Rank2.Parity

