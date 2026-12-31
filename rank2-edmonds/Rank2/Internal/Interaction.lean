import Rank2.Internal.Bundle

/-! Energy on a restriction containing just one defective pair.  We can
isolate that pair without extracting fourth-order coefficients.  The
state at a vertex is nonzero as soon as the restriction contains any
one neighbour of that vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

open Transfer Pencil
variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {a : Left m K} {b : Right m K} {C : Mid m K} {s : Support m} {t : Fin m → K}
    {F G : Frames m K} {W : Cells m K} {u : State m K} {i j k l : Fin m}

def isolate (a : Left m K) (i : Fin m) : Left m K :=
  Matrix.of fun r x => if x.1 = i then a r x else 0

theorem isolate_map (f : K →+* L) :
    (isolate a i).map f = isolate (a.map f) i := by
  ext r x; simp [isolate,apply_ite f]

theorem isolate_apply (a : Left m K) (b : Right m K) (i : Fin m) :
    (isolate a i * b) () () = (row a i * col b i) () () := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,isolate,ite_mul,Finset.sum_add_distrib]

theorem isolate_self (a : Left m K) (i : Fin m) :
    row (isolate a i) i = row a i := by
  ext r p; simp [isolate]

theorem isolate_ne (a : Left m K) (h : j ≠ i) :
    row (isolate a i) j = 0 := by
  ext r p; simp [isolate,h]

def response (G : Frames m K) (C : Mid m K) (b : Right m K)
    (s : Support m) (t : Fin m → K) : State m (FunctionField m K) :=
  let f := liftHom m K
  state (mapFrames f G) (res (C.map f) (displacement s t) * b.map f)

theorem Framed.response_ne (hf : Framed a b s F G) (hi : s i = true) (hj : s j = true)
    (hij : i ≠ j) (he : Internal.hit a C b i j ≠ 0) (t : Fin m → K) :
    response G C b s t i 1 () ≠ 0 := by
  intro hz
  have hv : Vanishes (isolate a i) C b s t := by
    ext r c
    cases r; cases c
    rw [isolate_map,Matrix.mul_assoc,isolate_apply]
    simpa only [response,state,Matrix.mul_apply,mapFrames, Matrix.map_apply,hf.output i hi,
      row_apply,Matrix.zero_apply] using hz
  have hy := hv.mixed hi hj
  simp only [mixed,Internal.hit,isolate_self,isolate_ne a hij.symm,
    Matrix.zero_mul,Matrix.zero_apply,add_zero] at hy
  exact he hy

def interaction (W : Cells m K) (u : State m K) (i j : Fin m) : K :=
  defect W i j * u i 0 () * u j 1 () + defect W j i * u j 0 () * u i 1 () -
    skewDefect W i j * u i 1 () * u j 1 ()

theorem skewDefect_comm (W : Cells m K) (i j : Fin m) :
    skewDefect W i j = skewDefect W j i := add_comm _ _

theorem interaction_comm (W : Cells m K) (u : State m K) (i j : Fin m) :
    interaction W u i j = interaction W u j i := by
  rw [interaction,interaction,skewDefect_comm W i j]
  ring

theorem interaction_energy (h : W j i 1 0 = - W i j 1 0) :
    energy W u i j + energy W u j i = interaction W u i j := by
  rw [energy,energy,interaction,h,offset,offset,defect,defect,skewDefect]
  ring

theorem Framed.diagonal_energy (hf : Framed a b s F G) (hl : Local a C b s)
    (hu : StateOn s u) (i : Fin m) : energy (cells F C G) u i i = 0 := by
  cases hi : s i
  · simp [energy,hu i hi]
  · rw [energy,offset,delta,hf.diag hl hi]; ring

theorem Framed.interaction_eq (hf : Framed a b s F G) (hl : Local a C b s)
    (hu : StateOn s u) (i j : Fin m) :
    energy (cells F C G) u i j + energy (cells F C G) u j i = interaction (cells F C G) u i j := by
  cases hi : s i
  · simp [energy,interaction,offset,hu i hi]
  cases hj : s j
  · simp [energy,interaction,offset,hu j hj]
  exact interaction_energy (hf.skew hl hi hj)

def Isolated (W : Cells m K) (s : Support m) (i j : Fin m) : Prop :=
  ∀ p q, s p = true → s q = true → ¬(p = i ∧ q = j) → ¬(p = j ∧ q = i) →
    defect W p q = 0 ∧ skewDefect W p q = 0

theorem Isolated.map (h : Isolated (cells F C G) s i j) (f : K →+* L) :
    Isolated (cells (mapFrames f F) (C.map f) (mapFrames f G)) s i j := by
  intro p q hp hq h₁ h₂
  obtain ⟨he,hz⟩ := h p q hp hq h₁ h₂
  constructor
  · simpa only [defect,delta,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
      using congrArg f he
  · simpa only [skewDefect,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
      using congrArg f hz

theorem Isolated.energy (h : Isolated (cells F C G) s i j)
    (hf : Framed a b s F G) (hl : Local a C b s)
    (hu : StateOn s u) (hij : i ≠ j) :
    ∑ p, ∑ q, energy (cells F C G) u p q = interaction (cells F C G) u i j := by
  let W := cells F C G
  let Z := interaction W u i j
  let g := fun p q => if p = i ∧ q = j then Z else 0
  have hd (p : Fin m) : Internal.energy W u p p - g p p = 0 := by
    have hn : ¬(p = i ∧ p = j) := by rintro ⟨rfl,rfl⟩; exact hij rfl
    simp [g,hn,W,hf.diagonal_energy hl hu]
  have hs (p q : Fin m) :
      Internal.energy W u p q - g p q + (Internal.energy W u q p - g q p) = 0 := by
    rw [sub_add_sub_comm,hf.interaction_eq hl hu]
    by_cases he : p = i ∧ q = j
    · obtain ⟨rfl,rfl⟩ := he
      simp [g,hij,hij.symm,Z,W]
    by_cases hk : q = i ∧ p = j
    · obtain ⟨rfl,rfl⟩ := hk
      simp [g,hij,hij.symm,Z,W,interaction_comm _ _ p q]
    simp [g,he,hk]
    cases hp : s p
    · simp [interaction,hu p hp]
    cases hq : s q
    · simp [interaction,hu q hq]
    obtain ⟨h₁,h₂⟩ := h p q hp hq he (fun v => hk v.symm)
    have h₃ := (h q p hq hp hk (fun v => he v.symm)).1
    simp [interaction,h₁,h₂,h₃]
  have hx := sum_skew (fun p q => Internal.energy W u p q - g p q) hd hs
  simp only [Finset.sum_sub_distrib] at hx
  rw [sub_eq_zero] at hx
  exact hx.trans (by simp [g,ite_and,Z,W])

theorem Isolated.eq_zero (h : Isolated (cells F C G) s i j)
    (hf : Framed a b s F G) (hv : Vanishes a C b s t) (hij : i ≠ j) :
    let f := liftHom m K
    interaction (cells (mapFrames f F) (C.map f) (mapFrames f G)) (response G C b s t) i j = 0 := by
  let f := liftHom m K
  let hr := of_regular (disp_regular C s t)
  have hf' := hf.map f
  have hl := hv.local_conditions.map f
  have hh := hf'.energy_sum hr (disp_supported s t)
  rw [(h.map f).energy hf' hl ((On.solve hr (disp_supported s t) (b.map f)).state _) hij,
    scales_disp] at hh
  unfold Vanishes at hv
  simp only [f,hv,Matrix.zero_apply,zero_mul] at hh
  exact hh

end Rank2.Internal

