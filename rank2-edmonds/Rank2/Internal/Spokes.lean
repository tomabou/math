import Rank2.Internal.LeafContract

/-! A universal vertex. Keep the diagonal scalars in the table, so
all displacements at leaves are still linear in the original variables.
The unused slots at the centre are the two response coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut
open scoped Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L] {i j k : Fin m}
    {W : Cells m K} {D : Frames m K} {h x : Fin m → K} {p : K} {A : Mid m K}
    {a : Left m K} {b : Right m K} {C : Mid m K}

structure Center (W : Cells m K) (k : Fin m) : Prop where
  alt : Alternates W
  full : ∀ i, i ≠ k → W i k 1 0 ≠ 0
  down : ∀ i, defect W i k = 0
  up : ∀ i, defect W k i = 0
  off : ∀ i, skewDefect W i k = 0

theorem center (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hk : ∀ i, i ≠ k → (system hl ha).edge i k) :
    Center (Rect.normal a C b) k := by
  have hf := hl.framed ha
  have hn (i : Fin m) (hi : i ≠ k) : hit a C b i k ≠ 0 := by
    rw [hf.hit C rfl rfl]; exact hk i hi
  refine ⟨alternates hl ha,hk,?_,?_,?_⟩
  · intro i
    by_cases hi : i = k
    · subst i; simp [defect,delta]
    exact hf.edge_equal hl rfl rfl (hn i hi)
  · intro i
    by_cases hi : i = k
    · subst i; simp [defect,delta]
    apply hf.edge_equal hl rfl rfl
    rw [hf.hit C rfl rfl,hf.skew hl (i := i) (j := k) rfl rfl,← hf.hit C rfl rfl]
    exact neg_ne_zero.mpr (hn i hi)
  · intro i
    by_cases hi : i = k
    · subst i; simp [skewDefect]
    exact hf.edge_cancel hl rfl rfl (hn i hi)

def lower : Mat2 K := !![0,0;1,0]
def base (M : Mat2 K) : Mat2 K := !![1,M 0 0;0,M 1 0]

def fan (W : Cells m K) (k : Fin m) : Frames m K := fun i => base (W i k)
def weight (W : Cells m K) (k : Fin m) (i : Fin m) := W i k 1 0

def f (W : Cells m K) (k i : Fin m) : Row K :=
  if i = k then 0 else line (W k i 0 0) (W k i 0 1 - W k k 0 1)

def g (W : Cells m K) (k i : Fin m) : Col K :=
  if i = k then column (W k k 0 1) (delta W k)
  else column (W i k 0 1) (W i k 1 1)

def tuned (W : Cells m K) (k : Fin m) : Cells m K :=
  fun i j => W i j - src * f W k j - g W k i * snk

def root (W : Cells m K) (k i j : Fin m) :=
  ((W i k 1 0 * W j k 1 0)⁻¹) •
    ((fan W k i).adjugate * tuned W k i j * fan W k j)

def table (W : Cells m K) (k : Fin m) : Cells m K :=
  fun i j => if i = k then (if j = k then 0 else 1)
    else if j = k then 1 else root W k i j

def expand (B : Cells m K) : Mid m K :=
  Matrix.of fun x y => B x.1 y.1 x.2 y.2

omit [Field K] in
@[simp] theorem block_expand (B : Cells m K) (i j : Fin m) : block (expand B) i j = B i j := rfl

structure Hub (A : Mid m K) (k : Fin m) : Prop where
  zero : block A k k = 0
  left : ∀ i, i ≠ k → block A k i = 1
  right : ∀ i, i ≠ k → block A i k = 1

structure Spokes (W : Cells m K) (k : Fin m) (D : Frames m K)
    (h : Fin m → K) (A : Mid m K) (p : K) : Prop where
  hub : Hub A k
  van : h k = 0
  live : ∀ i, i ≠ k → h i ≠ 0
  det : ∀ i, (D i).det = h i
  fst : ∀ i, D i 0 0 = 1
  snd : ∀ i, D i 1 0 = 0
  diag : W k k = p • 1
  inl : ∀ i, i ≠ k → W i k = D i * lower
  out : ∀ i, i ≠ k → W k i = -(lower * (D i).adjugate)
  body : ∀ i j, i ≠ k → j ≠ k → W i j = D i * block A i j * (D j).adjugate

theorem det_base (M : Mat2 K) : (base M).det = M 1 0 := by
  simp [Matrix.det_fin_two,base]

theorem Center.recover (hc : Center W k) (hi : i ≠ k) (hj : j ≠ k) :
    tuned W k i j = fan W k i * root W k i j * (fan W k j).adjugate := by
  have hdet (t : Fin m) : (fan W k t).det = W t k 1 0 := det_base _
  rw [root,Matrix.mul_smul,Matrix.smul_mul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_adjugate,hdet,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_adjugate,
    hdet,Matrix.mul_smul,Matrix.mul_one,smul_smul,smul_smul,
    mul_assoc,inv_mul_cancel₀ (mul_ne_zero (hc.full i hi) (hc.full j hj)),one_smul]

theorem Center.spokes (hc : Center W k) :
    Spokes (tuned W k) k (fan W k) (weight W k) (expand (table W k)) (W k k 0 0) := by
  refine ⟨⟨by simp [table],fun i hi => by simp [table,hi],fun i hi => by simp [table,hi]⟩,
    hc.alt.diag _,hc.full,fun i => det_base _,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tuned,f,g,column,delta,Matrix.mul_apply,src,snk,hc.alt.diag]
  · intro i hi
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [tuned,f,g,hi,column,fan,base,lower,snk,Matrix.mul_apply,Fin.sum_univ_two]
  · intro i hi
    have hu := hc.up i
    rw [defect,sub_eq_zero] at hu
    ext u v
    fin_cases u <;> fin_cases v <;> simp [tuned,f,g,hi,column,line,fan,base,lower,
      Matrix.adjugate_fin_two,snk,src,Matrix.mul_apply,hc.alt.flip i k,hu]
  · intro i j hi hj
    simp only [block_expand,table,ite_eq_right hi,ite_eq_right hj]
    exact hc.recover hi hj

theorem Center.scalar (hc : Center W k) (hi : i ≠ k) :
    ∃ z : K, block (expand (table W k)) i i = z • 1 := by
  have hd : tuned W k i i = (W i i 0 0 - W k i 0 0) • 1 := by
    have h := hc.down i
    have h' := hc.off i
    unfold defect delta at h
    unfold skewDefect at h'
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [tuned,src,snk,f,g,hi,column,line,Matrix.mul_apply,hc.alt.diag] <;>
      first | linear_combination -h' | linear_combination -h
  simp only [block_expand,table,ite_eq_right hi,root,hd,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.adjugate_mul,smul_smul]
  exact ⟨_,rfl⟩

end Rank2.Internal.Star
