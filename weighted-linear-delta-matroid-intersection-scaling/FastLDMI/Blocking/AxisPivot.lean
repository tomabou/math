import FastLDMI.Blocking.AxisSetup

/-! Fast deterministic principal pivot on an arbitrary physical axis.
The dimension and mask cardinality used in B14 refer to the given
matrix, regardless of the number of tags in the physical index. -/

namespace FastLDMI.Blocking.AxisPivot
open LDMI Finset Emit MM MM.Schur

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U]
    {A : LDMI.Mat U K} {n : ℕ} {B : Sq K n} {s : Finset U}
    {e : U ≃ Fin n} {axis : Axis U}
    {g : Kernels} {ε R T C D : ℝ}
variable [DecidableEq K]

def run (g : Kernels) (axis : Axis U) (A : LDMI.Mat U K) (s : Finset U) :=
  let e := axisCode axis
  let x := packRun e.value A
  let b := markRun e.value s
  let z := compressed g.wide g.menu b.value x.value
  let y := write axis e.value z.value.2
  (⟨(z.value.1,y.value),1+e.cost+2+x.cost+2+b.cost+2+4+z.cost+1+3+y.cost+1+2⟩ :
    Result (Bool × LDMI.Mat U K))

def task (g : Kernels) (axis : Axis U) :
    Scaling.Task (LDMI.Mat U K × Finset U) (Bool × LDMI.Mat U K) :=
  fun p z t => run g axis p.1 p.2 = ⟨z,t⟩

omit [Fintype U] in
theorem deterministic (g : Kernels) (axis : Axis U) :
    Scaling.Task.Deterministic (task (K:=K) g axis) :=
  fun h k => Result.mk.inj (h.symm.trans k)

noncomputable def rate (C D ε : ℝ) := factor C D ε + 100

theorem rate_pos (h : Realizes g ε R T C D) : 0 < rate C D ε := by
  have a := h.schur.pos
  have b := h.menu.pos
  unfold rate factor
  positivity

theorem minimum {m k : ℕ} (e : 0 < ε) :
    ((m+1:ℕ):ℝ)^2 ≤ min (first (m+1) k ε) (second (m+1) k ε) := by
  have a : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have l : ((m+1:ℕ):ℝ)^2 ≤ ((m+1:ℕ):ℝ)^(2+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le a (show (2:ℝ) ≤ 2+ε by linarith)
  unfold first second
  exact le_min (l.trans (le_add_of_nonneg_right (by positivity)))
    (l.trans (le_add_of_nonneg_right (by positivity)))

private theorem charge {a b m p r t k : ℕ} (e : 0 < ε) (x : a ≤ 22+23*m)
    (y : b ≤ 7*(m+1)^2) (z : p ≤ 3+5*m) (u : r ≤ 24*(m+1)^2)
    (h : (t:ℝ) ≤ factor C D ε * min (first (m+1) k ε) (second (m+1) k ε)) :
    ((1+a+2+b+2+p+2+4+t+1+3+r+1+2:ℕ):ℝ) ≤
      rate C D ε * min (first (m+1) k ε) (second (m+1) k ε) := by
  have q : 1+a+2+b+2+p+2+4+1+3+r+1+2 ≤ 100*(m+1)^2 := by nlinarith
  have hq : ((1+a+2+b+2+p+2+4+1+3+r+1+2:ℕ):ℝ) ≤
      100*min (first (m+1) k ε) (second (m+1) k ε) :=
    (show _ ≤ 100*((m+1:ℕ):ℝ)^2 from by exact_mod_cast q).trans
      (mul_le_mul_of_nonneg_left (minimum e) (by norm_num))
  push_cast at hq ⊢
  unfold rate
  linarith

theorem run_spec (h : Realizes g ε R T C D) (axis : Axis U) (A : LDMI.Mat U K) (s : Finset U) :
    let v := run g axis A s
    ResultOK A s v.value ∧
    (v.cost:ℝ) ≤ rate C D ε * min (first (axis.len+1) s.card ε)
      (second (axis.len+1) s.card ε) := by
  let e := (axisCode axis).value
  obtain ⟨p,k⟩ := pack_spec e A
  obtain ⟨a,b⟩ := mark_spec e s
  obtain ⟨_,z,t,u,v,w⟩ := h.pivot (pack e A) (mark e s)
  obtain ⟨x,l⟩ := write_spec axis e z.2
  rw [chosen,card_image_of_injective _ e.injective] at w
  have c := charge h.positive (axisCode_work axis) k b l w
  unfold compressedTask at u
  dsimp only at u
  dsimp only [run]
  rw [p,a,u]
  dsimp only
  rw [x]
  exact ⟨transfer v,c⟩

end FastLDMI.Blocking.AxisPivot
