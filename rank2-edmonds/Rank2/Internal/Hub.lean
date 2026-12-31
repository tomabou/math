import Rank2.Internal.Rotor

/-! Relate the centre block of the displaced two-port system to
the sum of local responses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D : Frames m K} {h x y : Fin m → K} {z : Col K} {p c : K} {A S : Mid m K}
    {u v : State m K}

def assemble (v : State m K) : Right m K := Matrix.of fun l => v l.1 l.2
@[simp] theorem slice (v : State m K) (i : Fin m) : col (assemble v) i = v i := rfl
@[simp] theorem restore (v : Right m K) : assemble (col v) = v := rfl

theorem col_port (A : Mid m K) (k i : Fin m) (z : Col K) :
    col (A * port k * z) i = block A i k * z := by
  rw [col_eq,block_eq,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem col_expand (A : Mid m K) (v : State m K) (i : Fin m) :
    col (A * assemble v) i = ∑ j, block A i j * v j := col_sum _ _ _

theorem Responds.eq (hr : Responds A v y z) (ha : Hub A k) (hy : y k = 0)
    (hs : Resolves A (scales y) S) :
    S * (A * port k * z) = assemble v := by
  apply Cut.unique hs
  have he (i : Fin m) : col (scales y * (A * port k * z + A * assemble v)) i = v i := by
    rw [col_scale]
    by_cases hi : i = k
    · subst i; rw [hy,zero_smul]; simpa [hy] using (hr k).symm
    rw [show col (A * port k * z + A * assemble v) i =
      col (A * port k * z) i + col (A * assemble v) i from rfl,
      col_port,col_expand,ha.right _ hi,Matrix.one_mul]
    exact (hr i).symm
  ext ⟨i,l⟩ t
  exact congrFun (congrFun (he i) l) t

theorem Responds.sum (hr : Responds A v y z) (ha : Hub A k) (hy : y k = 0)
    (hs : Resolves A (scales y) S) :
    ∑ i, v i = block (advance A S) k k * z := by
  have hk : v k = 0 := by simpa [hy] using hr k
  have he (i : Fin m) : v i = block A k i * v i := by
    by_cases hi : i = k
    · subst i; simp [hk]
    · rw [ha.left _ hi,Matrix.one_mul]
  calc
    ∑ i, v i = col (A * assemble v) k := by
      rw [col_expand]
      exact Finset.sum_congr rfl (fun i _ => he i)
    _ = block (advance A S) k k * z := by
      rw [← hr.eq ha hy hs,col_eq,block_eq,advance,Matrix.mul_add,Matrix.add_mul,← block_eq,
        ha.zero,zero_add]
      simp only [Matrix.mul_assoc]

theorem Responds.zero (hr : Responds A v y 0) (ha : Hub A k) (hy : y k = 0)
    (hs : Resolves A (scales y) S) : v = 0 := by
  have he := hr.eq ha hy hs
  rw [Matrix.mul_zero,Matrix.mul_zero] at he
  ext i l t
  exact congrFun (congrFun he.symm (i,l)) t

def ratio (x p : K) := x / (1-x*p)

theorem hub_values {x : K} {z v : Col K} (hp : 1-x*p ≠ 0)
    (he : z = x • (c • src + (p • z - lower * v))) :
    z 0 () = c*ratio x p ∧ z 1 () = -(ratio x p * v 0 ()) := by
  have h₀ := congrFun (congrFun he 0) ()
  have h₁ := congrFun (congrFun he 1) ()
  simp [lower,src,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h₀ h₁
  constructor <;> unfold ratio <;> field_simp <;>
    first | linear_combination h₀ | linear_combination h₁

def skew (M : Mat2 K) (x : K) := M 1 0 + (M 1 1 - M 0 0)*x - M 0 1*x^2

theorem Spokes.total (hw : Spokes W k D h A p) (hu : Driven W u x c)
    (hs : Resolves A (scales (amp x h)) S) (hp : 1-x k*p ≠ 0) :
    (∑ i, u i 1 ()) = c * skew (block (advance A S) k k) (ratio (x k) p) := by
  obtain ⟨h₁,h₂⟩ := hub_values hp (hw.hub_eq hu)
  have hv := (hw.responses hu).sum hw.hub (by simp [amp,hw.van]) hs
  rw [hw.project,h₂,hv,h₁]
  simp [column,skew,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem Spokes.null (hw : Spokes W k D h A p) (hu : Driven W u x 0)
    (hs : Resolves A (scales (amp x h)) S) (hp : 1-x k*p ≠ 0) :
    u = 0 := by
  obtain ⟨h₁,h₂⟩ := hub_values hp (hw.hub_eq hu)
  have hv := hw.responses hu
  have ht : column (0 : K) 0 = 0 := by ext t v; simp [column]
  rw [h₁,zero_mul,ht] at hv
  have he := hv.zero hw.hub (by simp [amp,hw.van]) hs
  rw [he] at h₂
  simp only [zero_mul] at h₁
  simp at h₂
  funext i
  by_cases hi : i = k
  · subst i; ext l t; cases t; fin_cases l
    · exact h₁
    · exact h₂
  have hm := congrArg (fun v : State m K => D i * v i) he
  simp only [interior,ite_eq_right hi,← Matrix.mul_assoc,Matrix.mul_adjugate,hw.det,
    Matrix.smul_mul,Matrix.one_mul,Pi.zero_apply,Matrix.mul_zero] at hm
  exact (smul_eq_zero.mp hm).resolve_left (hw.live i hi)

end Rank2.Internal.Star
