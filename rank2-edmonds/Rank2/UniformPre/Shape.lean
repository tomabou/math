import Rank2.UniformElim.Verified
import Rank2.UniformDense.Cell
import Rank2.Assembly.Encode

/-! All runtime indices are finite intervals. Encoding the two slots
of a variable uses two contiguous halves; the inverse uses comparison
and subtraction, with no table or permutation to discover. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

abbrev track (m : ℕ) := m+m
abbrev Reduced (m : ℕ) := Data (4*m) (4*m) m

def striped (m : ℕ) : Fin m ⊕ Fin m ≃ Line m where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun x => if x.2=0 then .inl x.1 else .inr x.1
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro ⟨i,k⟩; fin_cases k <;> rfl

def stripe (m : ℕ) : Line m ≃ Fin (track m) :=
  (striped m).symm.trans finSumFinEquiv

def flatten (m : ℕ) : Box m ≃ Fin (4*m) :=
  ((Equiv.sumCongr (stripe m) (stripe m)).trans finSumFinEquiv).trans
    (finCongr (by unfold track;omega))

def plain (n : ℕ) := Equiv.refl (Fin n)

/-- This is the interpretation of a vector matrix, not a data move. -/
def view (u : I ≃ Fin n) (v : J ≃ Fin p) (x : Array2 K n p) : Matrix I J K :=
  (graph x).submatrix u v

structure Shows (g : Gauge K) (b : ℕ) (u : I ≃ Fin n) (v : J ≃ Fin p)
    (A : Matrix I J K) (x : Array2 K n p) : Prop where
  eq : view u v x = A
  low : Small g b A

variable {u : I ≃ Fin n} {v : J ≃ Fin p} {t : T ≃ Fin q}
    {A : Matrix I J K} {x : Array2 K n p}

theorem Shows.raw (h : Shows g b u v A x) : Small g b (graph x) := by
  intro i j
  have he := h.low (u.symm i) (v.symm j)
  rwa [← h.eq,view,Matrix.submatrix_apply,u.apply_symm_apply,v.apply_symm_apply] at he

theorem Shows.of_raw (u : I ≃ Fin n) (v : J ≃ Fin p) {x : Array2 K n p}
    (h : Small g b (graph x)) : Shows g b u v (view u v x) x :=
  ⟨rfl,fun i j => h (u i) (v j)⟩

theorem Shows.mono (h : Shows g b u v A x) (hb : b ≤ c) : Shows g c u v A x :=
  ⟨h.eq,h.low.mono hb⟩

theorem view_mul [Fintype J] (u : I ≃ Fin n) (v : J ≃ Fin p) (t : T ≃ Fin q)
    {x : Array2 K n p} {y : Array2 K p q} {z : Array2 K n q}
    (hz : graph z=graph x * graph y) :
    view u t z = view u v x * view v t y := by
  unfold view
  rw [hz,Matrix.submatrix_mul_equiv]

theorem view_pivot [Fintype I] [Fintype J] (u : I ≃ Fin n) (v : J ≃ Fin p)
    {x : Array2 K n p} {y : Array2 K p n}
    (h : Elim.Pivot (graph x) r (graph y)) :
    Elim.Pivot (view u v x) r (view v u y) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i.trans u.symm.toEmbedding, j.trans v.symm.toEmbedding,?_,?_,?_,?_⟩
  · intro a ha l
    apply h.offRow (v a) _ (u l)
    rintro ⟨k,hk⟩
    exact ha ⟨k,(show v.symm (j k)=a by simp [hk])⟩
  · intro a ha l
    apply h.offCol (u a) _ (v l)
    rintro ⟨k,hk⟩
    exact ha ⟨k,(show u.symm (i k)=a by simp [hk])⟩
  · unfold view
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix]
    have hi : u ∘ (i.trans u.symm.toEmbedding) = i := by funext a; simp
    rw [hi,h.onRows]
  unfold view
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h.exact]

end Rank2.UniformPre
