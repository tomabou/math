import Rank2.Internal.ExchangeRaw

/-! A chart-free polynomial for the oriented defect. No minor in the
chosen basis needs to remain nonzero upon specialization. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Cut (src snk)
open scoped Matrix
variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {F G : Frames m K} {i j k : Fin m}

abbrev Ix := Fin 2 × Fin 2

section Ring
variable {R : Type} [CommRing R] (a : Left m R) (C : Mid m R) (b : Right m R)
def signal (i j : Fin m) := (row a i * block C i j * col b j) () ()
def tag (i : Fin m) := col b i * row a i
def trace (i j : Fin m) := col b j * row a i * block C i j -
    block C j i * col b i * row a j - signal a C b i j • (1 : Mat2 R)
def mark (i j : Fin m) (u v : Ix) :=
  trace a C b i j u.1 u.2 * tag a b i v.1 v.2 - tag a b j u.1 u.2 * trace a C b i i v.1 v.2
end Ring

theorem signal_hit (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) :
    signal a C b i j = hit a C b i j := rfl

theorem tag_ne (hf : Framed a b (Support.all m) F G) (i : Fin m) :
    ∃ w : Ix, tag a b i w.1 w.2 ≠ 0 := by
  by_contra! he
  have hz : tag a b i = 0 := by ext p q; exact he (p,q)
  have ht : G i * tag a b i * F i = src * snk := by
    rw [tag,←Matrix.mul_assoc,Cut.frame_src hf,Matrix.mul_assoc,Cut.frame_snk hf]
  rw [hz,Matrix.mul_zero,Matrix.zero_mul] at ht
  simpa [src,snk,Matrix.mul_apply] using congrArg (fun M : Mat2 K => M 0 1) ht

theorem active (hf : Framed a b (Support.all m) F G) : Active a b (Support.all m) := by
  intro i _
  obtain ⟨w,hw⟩ := tag_ne hf i
  constructor <;> intro h <;> exact hw (by simp [tag,h])

theorem bare (M N : Mat2 K) (he : N 1 0 = -M 1 0) :
    (src : Cut.Col K) * snk * M - N * src * snk - M 1 0 • (1 : Mat2 K) =
    (M 1 1 - N 0 0) • ((src : Cut.Col K) * snk) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [src,snk,Matrix.mul_apply,Fin.sum_univ_two,he]

theorem trace_eq (hf : Framed a b (Support.all m) F G)
    (hl : Local a C b (Support.all m)) (i j) :
    trace a C b i j = (cells F C G i j 1 1 - cells F C G j i 0 0) • tag a b j := by
  have h₁ : G j * (col b j * row a i * block C i j) * F j =
      (src : Cut.Col K) * snk * cells F C G i j := by
    rw [cells,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Cut.frame_src hf,Matrix.mul_assoc _ snk,Pulse.sink hf]
  have h₂ : G j * (block C j i * col b i * row a j) * F j =
      cells F C G j i * src * snk := by
    rw [cells,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ (row a j),
      Matrix.mul_assoc _ (F i) src,Pulse.source hf,Cut.frame_snk hf]
  have h₃ : G j * tag a b j * F j = src * snk := by
    rw [tag,←Matrix.mul_assoc,Cut.frame_src hf,Matrix.mul_assoc,Cut.frame_snk hf]
  have h₄ : G j * trace a C b i j * F j =
      G j * ((cells F C G i j 1 1 - cells F C G j i 0 0) • tag a b j) * F j := by
    rw [trace,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      h₁,h₂,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      mul_eq_one_comm.mp (hf.inv j rfl),Matrix.mul_smul,Matrix.smul_mul,h₃,
      signal_hit,hf.hit C rfl rfl]
    exact bare _ _ (hf.skew hl rfl rfl)
  have h₅ := congrArg (fun M => F j * M * G j) h₄
  simp only [←Matrix.mul_assoc,hf.inv j rfl,Matrix.one_mul] at h₅
  simpa only [Matrix.mul_assoc,hf.inv j rfl,Matrix.mul_one] using h₅

theorem mark_eq (hf : Framed a b (Support.all m) F G)
    (hl : Local a C b (Support.all m)) (i j) (u v : Ix) :
    mark a C b i j u v =
      defect (cells F C G) i j * tag a b j u.1 u.2 * tag a b i v.1 v.2 := by
  rw [mark,trace_eq hf hl,trace_eq hf hl,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,defect,delta]; ring

theorem mark_iff (hf : Framed a b (Support.all m) F G)
    (hl : Local a C b (Support.all m)) (i j) :
    defect (cells F C G) i j ≠ 0 ↔ ∃ u v, mark a C b i j u v ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := tag_ne hf j
    obtain ⟨v,hv⟩ := tag_ne hf i
    exact ⟨u,v,by rw [mark_eq hf hl]; exact mul_ne_zero (mul_ne_zero h hu) hv⟩
  rintro ⟨u,v,h⟩ hz
  rw [mark_eq hf hl,hz,zero_mul,zero_mul] at h
  contradiction

end Rank2.Internal.Plain
