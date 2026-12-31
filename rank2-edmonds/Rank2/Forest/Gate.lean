import Rank2.Forest.Secondary

/-! Restricting a single-point move to its two coordinates.
The two-dimensional response belongs to the span of the current
input and its first image. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {C S : Mid m K} {b : Right m K}
    {i j r s : Fin m} {x : K}

theorem port_left (i : Fin m) : (port (K := K) i)ᵀ * port (K := K) i = 1 := by
  rw [port_mul]
  ext k l
  simp [port,Matrix.one_apply]

theorem pin_idem (i : Fin m) : pin (K := K) i * pin i = pin i := by
  rw [pin,Matrix.mul_assoc,← Matrix.mul_assoc (port (K := K) i)ᵀ,port_left,Matrix.one_mul]

theorem gate_left (h : Resolves C (x • pin j) S) : pin j * S = S := by
  have he := congrArg (pin j * ·) h.left
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_smul,pin_idem,h.left] at he
  exact he.symm

theorem gate_right (h : Resolves C (x • pin j) S) : S * pin j = S := by
  have he := congrArg (· * pin j) h.right
  rw [Matrix.add_mul,Matrix.mul_assoc (S*C),Matrix.smul_mul,pin_idem,h.right] at he
  exact he.symm

theorem gate_factor (h : Resolves C (x • pin j) S) :
    port (K := K) j * block S j j * (port (K := K) j)ᵀ = S := by
  calc
    _ = pin j * S * pin j := by simp only [block_eq,pin,Matrix.mul_assoc]
    _ = S := by rw [gate_left h,gate_right h]

theorem gate_move (h : Resolves C (x • pin j) S) (b : Right m K) (r : Fin m) :
    col (moveR C S b) r = col b r + block C r j * (block S j j * col b j) := by
  calc
    _ = col b r + (port (K := K) r)ᵀ * C * (port (K := K) j * block S j j * (port (K := K) j)ᵀ) * b := by
      rw [gate_factor h]
      simp only [moveR,col_eq,Matrix.mul_add,Matrix.mul_assoc]
    _ = _ := by simp only [block_eq,col_eq,Matrix.mul_assoc]

theorem gate_advance (h : Resolves C (x • pin j) S) (r s : Fin m) :
    block (advance C S) r s =
      block C r s + block C r j * block S j j * block C j s := by
  calc
    _ = block C r s + (port (K := K) r)ᵀ * C * (port (K := K) j * block S j j * (port (K := K) j)ᵀ) * C * port (K := K) s := by
      rw [gate_factor h]
      simp only [advance,block_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    _ = _ := by simp only [block_eq,Matrix.mul_assoc]

theorem gate_eq (h : Resolves C (x • pin j) S) (v : Vec K) :
    block S j j * v = x • v + x • (block S j j * (block C j j * v)) := by
  have he := congrArg (fun A => (port (K := K) j)ᵀ * A * port (K := K) j * v) h.right
  have h₁ : (port (K := K) j)ᵀ * pin j * port (K := K) j = (1 : Box2 K) := by
    rw [pin,← Matrix.mul_assoc,port_left,Matrix.one_mul,port_left]
  have hpi : pin (K := K) j * port (K := K) j = port (K := K) j := by
    rw [pin,Matrix.mul_assoc,port_left,Matrix.mul_one]
  have h₂ : (port (K := K) j)ᵀ * (S*C*pin j) * port (K := K) j * v =
      block S j j * (block C j j * v) := by
    calc
      _ = (port (K := K) j)ᵀ * ((S * pin j)*C*pin j) * port (K := K) j * v := by rw [gate_right h]
      _ = _ := by
        rw [Matrix.mul_assoc (port (K := K) j)ᵀ _ (port (K := K) j),
          Matrix.mul_assoc ((S * pin j)*C),hpi]
        simp only [pin,block_eq,Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,h₁,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,h₂,← block_eq] at he
  exact he.symm

theorem gate_preserves (h : Resolves C (x • pin j) S)
    {u : Vec K} (hu : u ≠ 0) {z : K} (hz : block C j j * u = z • u) :
    ∃ y : K, block S j j * u = y • u := by
  have he := gate_eq h u
  rw [hz,Matrix.mul_smul,smul_smul] at he
  have hf : (1 - x*z) • (block S j j * u) = x • u := by
    rw [sub_smul,one_smul]
    exact sub_eq_iff_eq_add.mpr he
  have hne : 1-x*z ≠ 0 := by
    intro e
    rw [e,zero_smul] at hf
    have : x = 0 := by
      by_contra hn
      exact smul_ne_zero hn hu hf.symm
    simp [this] at e
  refine ⟨(1-x*z)⁻¹*x,?_⟩
  rw [← smul_smul,← hf,inv_smul_smul₀ hne]

theorem span_two {u v : Vec K} (h : wedge u v ≠ 0) (w : Vec K) :
    ∃ x y : K, w = x • u + y • v := by
  have hu : u ≠ 0 := fun e => h (by rw [e,zero_wedge])
  let y := wedge u w / wedge u v
  have he : wedge u (w - y • v) = 0 := by
    rw [wedge_sub,wedge_smul,show y = wedge u w / wedge u v from rfl,div_mul_cancel₀ _ h,sub_self]
  obtain ⟨x,hx⟩ := (parallel hu).mp he
  exact ⟨x,y,sub_eq_iff_eq_add.mp hx⟩

theorem gate_span (h : Resolves C (x • pin j) S) {u : Vec K} (hu : u ≠ 0) :
    ∃ y z : K, block S j j * u = y • u + z • (block C j j * u) := by
  by_cases he : wedge u (block C j j * u) = 0
  · obtain ⟨z,hz⟩ := (parallel hu).mp he
    obtain ⟨y,hy⟩ := gate_preserves h hu hz
    exact ⟨y,0,by rw [zero_smul,add_zero,hy]⟩
  · exact span_two he _

end Rank2.Forest
