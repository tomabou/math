import Rank2.Internal.Universal

/-! Concrete coordinates for generic displacements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil

variable {m : ℕ} {K L : Type} [Field K] [Field L] {s w : Support m} {t : Fin m → K}
    {x y : Fin m → K} {a : Left m K} {C : Mid m K} {b : Right m K}

def Supported (s : Support m) (x : Fin m → K) : Prop :=
  ∀ i, s i = false → x i = 0

theorem Supported.add (h : Supported s x) (d : Supported s y) :
    Supported s (x+y) := fun i hi => by simp [h i hi,d i hi]

theorem Supported.mono (h : Supported w x) (d : w ≤ s) :
    Supported s x := by
  intro i hi
  apply h
  cases he : w i
  · rfl
  · simpa [hi] using (Support.of_true d he)

theorem Supported.map (h : Supported s x) (f : K →+* L) :
    Supported s (f ∘ x) := fun i hi => by simp [h i hi]

def disp (s : Support m) (t : Fin m → K) : Fin m → FunctionField m K :=
  algebraMap (Pol m K) _ ∘ variableAt s t

theorem disp_supported (s : Support m) (t : Fin m → K) : Supported s (disp s t) :=
  fun i hi => by simp [disp,variableAt,hi]

theorem scales_disp (s : Support m) (t : Fin m → K) :
    scales (disp s t) = displacement s t := by
  rw [← scale_variableAt,scale_map]; rfl

theorem disp_regular (C : Mid m K) (s : Support m) (t : Fin m → K) :
    regular (C.map (liftHom m K)) (scales (disp s t)) := by
  rw [scales_disp]; exact displacement_regular _ _ _

theorem scales_add (x y : Fin m → K) : scales (x+y) = scales x + scales y := by
  ext i j
  by_cases e : i = j <;> simp [scales,e]

theorem scales_map (x : Fin m → K) (f : K →+* L) :
    (scales x).map f = scales (f ∘ x) := scale_map f x

theorem vanishes_of_test
    (h : ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin m → L), Supported s x →
      ∀ S : Mid m L, Resolves (C.map f) (scales x) S → a.map f * S * b.map f = 0) :
    Vanishes a C b s t := by
  rw [Vanishes, ← scales_disp]
  exact h _ _ (disp s t) (disp_supported s t) _ (of_regular (disp_regular _ _ _))

end Rank2.Internal
