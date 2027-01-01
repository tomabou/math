import RankTwo

/-! # Scalar coordinates of two-dimensional blocks -/
set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F : Type} [Field F]

def entryV (v : Space I F) (j : I × Bool) : F :=
  if j.2 then (v j.1).2 else (v j.1).1

def coordV [DecidableEq I] (F : Type) [Field F] (j : I × Bool) : Space I F :=
  ins j.1 (if j.2 then f F else e F)

@[simp] theorem entryV_add (v w : Space I F) (j : I × Bool) :
    entryV (v+w) j = entryV v j + entryV w j := by
  simp [entryV]
  split <;> rfl

@[simp] theorem entryV_smul (t : F) (v : Space I F) (j : I × Bool) :
    entryV (t • v) j = t * entryV v j := by
  simp only [entryV]
  split <;> rfl

variable [DecidableEq I]

def netC (p : Net I F) : Matrix (I × Bool) (I × Bool) F :=
  Matrix.of fun i j => entryV (p.C (coordV F j)) i
def netA (p : Net I F) (j : I × Bool) : F := p.a (coordV F j)

@[simp] theorem entryV_coordV (i j : I × Bool) :
    entryV (coordV F j) i = if i = j then 1 else 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    by_cases h : i = j <;> simp [entryV,coordV,h,e,f]

theorem sum_coordV [Fintype I] (v : Space I F) :
    ∑ i, entryV v i • coordV F i = v := by
  funext i
  simp [Fintype.sum_prod_type,entryV,coordV,Finset.sum_apply,
    smul_ite,Finset.sum_add_distrib,e,f]

theorem at_coordV [Fintype I] (a : Space I F →ₗ[F] F) (v : Space I F) :
    a v = ∑ i, a (coordV F i) * entryV v i := by
  conv_lhs => rw [← sum_coordV v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- A directed interaction is a contraction of one block with its
corresponding row and column. -/
theorem Net.H_coordinates (p : Net I F) (i j : I) :
    p.H i j =
      netA p (i,false) * (netC p (i,false) (j,false) * entryV p.b (j,false) +
        netC p (i,false) (j,true) * entryV p.b (j,true)) +
      netA p (i,true) * (netC p (i,true) (j,false) * entryV p.b (j,false) +
        netC p (i,true) (j,true) * entryV p.b (j,true)) := by
  change p.row i (p.block i j (p.b j)) =
    p.row i (e F) * ((p.block i j (e F)).1 * (p.b j).1 + (p.block i j (f F)).1 * (p.b j).2) +
    p.row i (f F) * ((p.block i j (e F)).2 * (p.b j).1 + (p.block i j (f F)).2 * (p.b j).2)
  rw [coordinates (p.block i j (p.b j)),map_add,map_smul,map_smul,image (p.block i j)]
  simp only [smul_eq_mul,Prod.fst_add,Prod.snd_add,smulFirst,smulSecond]
  ring

end SymbolicRank
