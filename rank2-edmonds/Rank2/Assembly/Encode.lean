import Rank2.Stage
import Rank2.Priority.Order

/-! Explicit conversion of the three compressed buffers into another
factored instance. The dimension and all coordinate maps are static. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}

abbrev side (m : ℕ) := m*4
abbrev Instance (m : ℕ) := Data (side m) (side m) m

/-- A fixed-cost address calculation. Select the block by the upper
half test, then divide the local ordinal by two to recover the pair. -/
def box (m : ℕ) : Fin (side m) ≃ Box m :=
  (finCongr (show side m = m*2 + m*2 by unfold side; omega)).trans
    (finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr finProdFinEquiv.symm))

def constant (B : Basic m K) : Matrix (Box m) (Box m) K :=
  fromBlocks 0 0 (-B.E) 1

def cols (B : Basic m K) : Matrix (Box m) (Line m) K :=
  fromRows B.D B.Z

def rows (m : ℕ) (K : Type) [Field K] : Matrix (Line m) (Box m) K :=
  fromCols 0 1

def instanceOf (B : Basic m K) : Instance m K :=
  (fun i j => constant B (box m i) (box m j),
   fun l i r => cols B (box m i) (l,r),
   fun l r j => rows m K (l,r) (box m j))

theorem value (B : Basic m K) (X : Matrix (Line m) (Line m) K) :
    B.value X = constant B + cols B * X * rows m K := by
  unfold Core.value constant cols rows
  rw [fromRows_mul, fromRows_mul_fromCols]
  ext i j
  cases i <;> cases j <;> simp

theorem indexed (B : Basic m K) (X : Matrix (Line m) (Line m) K) :
    base (instanceOf B) + u (instanceOf B) * X * Pencil.v (instanceOf B) =
    (B.value X).submatrix (box m) (box m) := by
  rw [value]
  ext i j
  simp [base,u,Pencil.v,instanceOf,Matrix.mul_apply]

theorem at_eq (B : Basic m K) (s : Support m) (t : Fin m → K) :
    atPoint (instanceOf B) s t = (B.value (scales (masked s t))).submatrix (box m) (box m) := by
  rw [atPoint_formula,indexed]

theorem numeric_eq (B : Basic m K) (s : Support m) (t : Fin m → K) :
    numeric (instanceOf B) s t = (B.value (scales (masked s t))).rank := by
  rw [numeric,at_eq,Matrix.rank_submatrix]

theorem instance_map (B : Basic m K) (f : K →+* L) :
    instanceOf (B.map f) = extend f (instanceOf B) := by
  apply Prod.ext
  · funext i j
    simp only [instanceOf,extend,constant,Core.map]
    cases box m i <;> cases box m j <;> simp [Matrix.one_apply,apply_ite]
  · apply Prod.ext
    · funext l i r
      simp only [instanceOf,extend,cols,Core.map]
      cases box m i <;> rfl
    · funext l r j
      simp only [instanceOf,extend,rows]
      cases box m j <;> simp [Matrix.one_apply,apply_ite]

theorem rank_instance (B : Basic m K) (s : Support m) :
    Pencil.rank (instanceOf B) s = reducedRank B s := by
  let f := liftHom m K
  have h₁ : (base (instanceOf B)).map f = base (instanceOf (B.map f)) := by
    rw [instance_map]; rfl
  have h₂ : (u (instanceOf B)).map f = u (instanceOf (B.map f)) := by
    rw [instance_map]; rfl
  have h₃ : (Pencil.v (instanceOf B)).map f = Pencil.v (instanceOf (B.map f)) := by
    rw [instance_map]; rfl
  rw [Pencil.rank,fracRank,symbolic_formula,show liftHom m K = f from rfl,h₁,h₂,h₃,
    indexed,Matrix.rank_submatrix]
  rfl

def Keeps (full : Bool) (B : Basic m K) (y : ℕ × Support m) :=
  y.1 = Pencil.rank (instanceOf B) (Support.all m) ∧
    (full = true → Pencil.First (instanceOf B) y.2)

theorem descend {full : Bool} {y : ℕ × Support m} {f : K →+* L}
    (h : Keeps full (B.map f) y) : Keeps full B y := by
  unfold Keeps Pencil.First at *
  simp only [instance_map,rank_extend] at h
  exact h

theorem shifted_rank (ha : Universal (base a) (u a) (Pencil.v a) i B) (s : Support m) :
    2*m + Pencil.rank a s = i + Pencil.rank (instanceOf B) s := by
  rw [rank_instance,rank_reduction ha s]

theorem first_of_instance (ha : Universal (base a) (u a) (Pencil.v a) i B)
    (ho : Pencil.First (instanceOf B) s) : Pencil.First a s := by
  have h₀ := shifted_rank ha s
  have h₁ := shifted_rank ha (Support.all m)
  refine ⟨?_,fun i hi => ?_⟩
  · have := ho.1
    omega
  · have := ho.2 i hi
    have := shifted_rank ha (Support.front s i)
    omega

end Rank2.Assembly
