import Rank2.Internal.Ports3

/-! Convert the boundary factorization back to the input coordinates,
including the two marker identities. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {K : Type} [Field K] {m : ℕ}
    {W : Cells m K} {i z u w : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {F G : Frames m K} {s t : Support m}
    {f : Fin m → Row K} {g : Fin m → Col K} {q r : K}

def west (F : Frames m K) (W : Cells m K) (i z : Fin m) :=
  loadCol F (fun u => baseC (W i z) (W u z))

def north (G : Frames m K) (W : Cells m K) (i z : Fin m) :=
  loadRow G (fun w => baseR (W i z) (W i w))

theorem unframe (hf : Framed a b (Support.all m) F G) (i j : Fin m) {M N : Mat2 K}
    (h : G i * M * F j = G i * N * F j) : M = N := by
  have he := congrArg (fun X => F i * X * G j) h
  simp only [← Matrix.mul_assoc,hf.inv i rfl,Matrix.one_mul] at he
  simpa only [Matrix.mul_assoc,hf.inv j rfl,Matrix.mul_one] using he

theorem unframe_diag (hf : Framed a b (Support.all m) F G) (i : Fin m) {M : Mat2 K} {x : K}
    (h : G i * M * F i = x • 1) : M = x • 1 := by
  refine unframe hf i i ?_
  rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,mul_eq_one_comm.mp (hf.inv i rfl)]

theorem product (hf : Framed a b (Support.all m) F G) (i : Fin m)
    (v : Left m K) (u : Right m K) :
    row v i * col u i = (row v i * F i) * (G i * col u i) := by
  rw [Matrix.mul_assoc,hf.reduce rfl]

theorem plugged (hf : Framed a b (Support.all m) F G) (he : W = cells F C G)
    (hh : ∀ u w, s u = true → t w = true → FitsCells W i z u w)
    (hF : ∀ w, t w = true → f w = feedF (W i w) q)
    (hG : ∀ u, s u = true → g u = feedG (W i z) (W u z) q) :
    Cross (closed a C b (loadRow G f) (loadCol F g)) (west F W i z) (north G W i z) s t := by
  intro u w hu hw
  apply unframe hf u w
  change cells F _ G u w = _
  rw [cells_closed hf,← he,hF _ hw,hG _ hu,(fits_cells.mp (hh u w hu hw)).1,
    border_rank,← Matrix.mul_assoc (G u),Matrix.mul_assoc _ (row _ w),
    west,north,loadCol_ok hf,loadRow_ok hf]

theorem marked (hf : Framed a b (Support.all m) F G) (he : W = cells F C G)
    (hi : W i i 1 0 = 0) (hn : W i z 1 0 ≠ 0) (hn' : W z i 1 0 ≠ 0)
    (hd : defect W i z = 0) (hq : W i i 0 1 - W z i 0 1 = q-r)
    (hF : f i = feedF (W z i) r) (hG : g i = feedG (W i z) (W i z) q) :
    Marker a (closed a C b (loadRow G f) (loadCol F g)) b (west F W i z) (north G W z i)
      i (W i z 1 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := marker_eqs (M := W i z) hn'
  refine ⟨hn,?_,?_,?_,?_,W i i 1 1-W i z 1 1,?_⟩
  · rw [product hf,frame_snk hf,frame_src hf]
    ext u v; simp [src,snk,Matrix.mul_apply]
  · rw [product hf,frame_snk hf,west,loadCol_ok hf]
    exact h₁
  · rw [product hf,north,loadRow_ok hf,frame_src hf]
    exact h₂
  · rw [product hf,north,loadRow_ok hf,west,loadCol_ok hf]
    exact h₃
  · apply unframe_diag hf i
    change cells F _ G i i = _
    rw [cells_closed hf,← he,hF,hG]
    exact border_diag _ _ _ _ _ hd hq hi

end Rank2.Internal.Cut

