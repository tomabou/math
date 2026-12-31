import Rank2.UniformPre.Engines

/-! Two-dimensional emission and entrywise subtraction. The only
runtime buffer constructors here are nested calls to the paid vector
loops from UniformDense. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

def table (f : Fin n → Fin p → Run K) : Run (Array2 K n p) :=
  fill fun i => fill (f i)

def tableW (n p w : ℕ) := fillW n (fillW p w)
def area (N : ℕ) := 130*(N*N)

theorem table_bound (hN : 0 < N) (hn : n ≤ N) (hp : p ≤ N) (hw : w ≤ 75) :
    tableW n p w ≤ area N := by
  have hnp := Nat.mul_le_mul hn hp
  have h₁ := Nat.le_mul_of_pos_right N hN
  have h₂ := Nat.mul_pos hN hN
  have ht := Nat.mul_le_mul hnp hw
  unfold tableW area fillW
  ring_nf at hnp ht h₁ h₂ ⊢
  omega

variable {i : I ≃ Fin n} {j : J ≃ Fin p} {A F : Matrix I J K}
    {f f' : Fin n → Fin p → Run K}

theorem table_ok (hf : ∀ u v,
    Post (f u v) w b (fun x => x=A (i.symm u) (j.symm v) ∧ height g x ≤ b)) :
    Post (table f) (tableW n p w) b (Shows g b i j A) := by
  apply (fill_ok (fun u => fill_ok (hf u))).imp
  intro y hy
  have h : ∀ r t, view i j y r t = A r t ∧ height g (view i j y r t) ≤ b := by
    intro r t
    have h := hy (i r) (j t)
    rw [i.symm_apply_apply,j.symm_apply_apply] at h
    exact h
  have he : view i j y=A := Matrix.ext fun r t => (h r t).1
  exact ⟨he,fun r t => (h r t).1 ▸ (h r t).2⟩

omit [Field K] in
theorem table_same (hf : ∀ u v, Same (f u v) (f' u v)) : Same (table f) (table f') :=
  fill_same fun u => fill_same (hf u)

def difference (h : K → ℕ) (x y : Array2 K n p) : Run (Array2 K n p) :=
  table fun u v => UniformDense.binary h .sub
    (UniformDense.read h x u v) (UniformDense.read h y u v)

theorem Shows.cell {x : Array2 K n p} (ha : Shows g b i j A x) (u : Fin n) (v : Fin p) :
    Post (UniformDense.read (height g) x u v) 5 b (fun z => z=A (i.symm u) (j.symm v)) := by
  have hh := ha.raw u v
  refine ⟨?_,le_rfl,hh⟩
  rw [← ha.eq,view,Matrix.submatrix_apply,i.apply_symm_apply,j.apply_symm_apply]
  rfl

theorem difference_ok {x y : Array2 K n p} (hN : 0 < N) (hn : n ≤ N) (hp : p ≤ N)
    (ha : Shows g b i j A x) (hf : Shows g c i j F y) :
    Post (difference (height g) x y) (area N) (b+c+3) (Shows g (b+c+3) i j (A-F)) := by
  apply Post.mono _ (table_bound hN hn hp (show 5+5+12 ≤ 75 by decide)) le_rfl
  apply table_ok
  intro u v
  have h₀ := ha.low (i.symm u) (j.symm v)
  have h₁ := hf.low (i.symm u) (j.symm v)
  have h₂ := height_sub h₀ h₁
  have ht := UniformDense.binary_ok (g:=g) (ha.cell u v) (hf.cell u v) .sub
  simp only [UniformDense.Binary.eval] at ht
  exact ⟨⟨ht.val,ht.val.symm ▸ h₂⟩,ht.work,ht.peak.trans (by omega)⟩

theorem difference_same (h h' : K → ℕ) (x y : Array2 K n p) :
    Same (difference h x y) (difference h' x y) :=
  table_same fun u v => UniformDense.binary_same (UniformDense.read_same h h' x u v)
    (UniformDense.read_same h h' y u v) .sub

end Rank2.UniformPre
