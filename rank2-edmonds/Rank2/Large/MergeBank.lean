import Rank2.Large.TrialBound

/-! Two uses of simultaneous alignment. Local probes have constant
condition count. The outer pass aligns all retained colour classes. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}

structure MergeBank (d r : ℕ) (Z : ℕ[X]) where
  align : ∀ m u, Merge.Many d m 2 u
  valid : ∀ m u, width m ≤ r^3200 → width u ≤ r^33 →
    Merge.Aligns (align m u) (r^8067) Z
  short : ∀ m, m ≤ r^33 → Merge.Aligns (align m 3) (r^5578) Z

namespace MergeBank
variable {u a w : ℕ} {D : ℝ}

def localCalls (f : MergeBank d r Z) : Contact.Aligner d (r^33) (r^5578) Z :=
  ⟨fun m => f.align m 3,f.short⟩

theorem increase {v : ℕ} {k : Merge.Many d m 2 u}
    (h : Merge.Aligns k w Z) (hw : w ≤ v) : Merge.Aligns k v Z := by
  intro K _ _ g b c z A hz ha
  obtain ⟨y,hy,hg,he⟩ := h K g b c z A hz ha
  exact ⟨y,hy.weaken hw le_rfl,hg,he⟩

theorem bound (hr : 1 ≤ r) (hD : D ≤ r)
    (hm : width m ≤ r^(2*a)) (hu : width u ≤ r^33)
    (hw : (w:ℝ) ≤ D*(width u:ℝ)^(1+(1:ℝ)/4)*(width m:ℝ)^(9/4+(1:ℝ)/4)) :
    w ≤ r^(67+5*a) := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (width u:ℝ)^(1+(1:ℝ)/4) ≤ (r:ℝ)^(66:ℕ) := calc
    _ ≤ ((r:ℝ)^(33:ℕ))^(1+(1:ℝ)/4) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)
    _ ≤ _ := by
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have h₂ : (width m:ℝ)^(9/4+(1:ℝ)/4) ≤ (r:ℝ)^(5*a) := calc
    _ ≤ ((r:ℝ)^(2*a))^(9/4+(1:ℝ)/4) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
      push_cast
      congr 1
      ring
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,pow_add,show (67:ℕ) = 66+1 from rfl,pow_succ']
  exact hw.trans (mul_le_mul (mul_le_mul hD h₁ (by positivity) (by positivity))
    h₂ (by positivity) (by positivity))

theorem family (h : Merge.ManySpeed 2 (1/4)) :
    ∃ q l Z, ∀ r ≥ q, ∀ d, l*r^33 ≤ d → Nonempty (MergeBank d r Z) := by
  obtain ⟨l,D,Z,_,h⟩ := h
  refine ⟨⌈D⌉₊+4,l,Z,?_⟩
  intro r hr d hd
  have h₁ : 1 ≤ r := by omega
  have h₂ : D ≤ r := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
  classical
  let choose : ∀ m u, Merge.Many d m 2 u := fun m u =>
    if e : l*width u ≤ d then (h d m u e).choose else .tab fun _ => .lit false
  have ok (m u : ℕ) (hu : width u ≤ r^33) :
      ∃ w, Merge.Aligns (choose m u) w Z ∧
        (w:ℝ) ≤ D*(width u:ℝ)^(1+(1:ℝ)/4)*(width m:ℝ)^(9/4+(1:ℝ)/4) := by
    have e : l*width u ≤ d := (Nat.mul_le_mul_left _ hu).trans hd
    simp only [choose,dite_eq_left e]
    exact (h d m u e).choose_spec
  refine ⟨choose,?_,?_⟩
  · intro m u hm hu
    obtain ⟨w,h₃,h₄⟩ := ok m u hu
    exact increase h₃ (bound h₁ h₂ (a := 1600) hm hu h₄)
  · intro m hm
    have hu : width 3 ≤ r^33 := (show 4 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
    have hm' : width m ≤ r^(2*17) := by
      unfold width
      exact (((Mono.const r 1).sum (Mono.one hm) h₁).shift (by omega))
    obtain ⟨w,h₃,h₄⟩ := ok m 3 hu
    exact increase h₃ ((bound h₁ h₂ hm' hu h₄).trans (Nat.pow_le_pow_right h₁ (by decide)))

end MergeBank
end Rank2.Large.Batch
