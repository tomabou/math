import Rank2.Forest.Partners

/-!
# Row space for the three projected tables

All updates use old projected right factors and the few changing
directions of Q. Stable singleton candidates need no extra
representative row when the block projection is taken.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Internal Matrix

variable {I J U K : Type} [Field K] [Fintype I]
    {m : ℕ} {Y : Matrix I J K} {M N : Matrix U J K} {B : J → Bool}

theorem Spans.all_rows (h : ∀ i, Spans Y (Space.atRow M i)) : Spans Y M := by
  choose D hd using h
  refine ⟨Matrix.of (fun i => D i ()),?_⟩
  ext i j
  exact congrArg (fun X => X () j) (hd i)

theorem Matches.all_rows (h : ∀ i, Matches B Y (atRow M i)) : Matches B Y M := by
  choose A ha he using h
  refine ⟨Matrix.of (fun i => A i ()),Spans.all_rows ?_,?_⟩
  · intro i
    exact ha i
  · ext i j
    exact congrArg (fun X => X () j) (he i)

theorem Matches.atRow (h : Matches B Y M) (i : U) :
    Matches B Y (Space.atRow M i) := h.rows (fun _ => i)

theorem Matches.smul (h : Matches B Y M) (x : K) :
    Matches B Y (x • M) := by
  obtain ⟨A,ha,he⟩ := h
  have hf (X : Matrix U J K) : cut B (x • X) = x • cut B X := by
    ext i j
    cases e : B j <;> simp [e]
  exact ⟨_,ha.smul x,by rw [hf,hf,he]⟩
theorem Matches.zero (h : ∀ i j, B j = false → M i j = 0) : Matches B Y M := by
  refine ⟨0,.zero _,?_⟩
  rw [cut_zero_iff.mpr h,cut_zero_iff.mpr (by intro i j hj; rfl)]

theorem Matches.residual {b : Matrix U Unit K} {p : U}
    (h : Matches B Y M) : Matches B Y (Space.residual b p M) :=
  (h.smul _).sub ((h.atRow p).left _)

theorem ratio_matches {i p : U} {b : Matrix U Unit K} (hp : b p () ≠ 0)
    (hm : Spans Y (atRow M p)) (hr : ∀ j, B j = false → residual b p M i j = 0) :
    Matches B Y (atRow M i) := by
  refine ⟨_,hm.smul (b i () / b p ()),?_⟩
  ext ⟨⟩ j
  cases hj : B j
  · rw [cut_apply,cut_apply,hj]
    simp only [Bool.false_eq_true,↓reduceIte,atRow_apply,Matrix.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,eq_div_iff hp,mul_comm]
    have h := hr j hj
    rw [residual_apply] at h
    exact sub_eq_zero.mp h
  · simp [hj]

variable [Fintype J]

theorem projected {Q Q₀ : Matrix J J K}
    (h : Spans Y ((M-N)*Q₀)) (hq : Spans Y (Q-Q₀)) :
    Spans Y (M*Q-N*Q₀) := by
  have hm := h.add (hq.left M)
  rw [Matrix.sub_mul,Matrix.mul_sub] at hm
  have he : M*Q₀ - N*Q₀ + (M*Q - M*Q₀) = M*Q - N*Q₀ := by abel
  exact he ▸ hm
theorem first {Q Q₀ : Matrix J J K}
    (h : Spans Y ((M-N)*Q₀)) (hq : Spans Y (Q-Q₀)) (hz : N*Q₀ = 0) :
    Spans Y (M*Q) := by
  simpa only [hz,sub_zero] using projected h hq

omit [Fintype J] in
theorem second {i : U} (h : Spans Y (M-N)) (hz : ∀ j, N i j = 0) :
    Spans Y (atRow M i) := by
  have he : atRow (M-N) i = atRow M i := by ext ⟨⟩ j; simp [hz]
  exact he ▸ h.atRow i

end Rank2.Forest.Space
