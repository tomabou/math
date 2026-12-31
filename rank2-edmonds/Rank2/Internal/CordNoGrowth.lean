import Rank2.Internal.CordSelect

/-! A companion of the prime response criterion. The new graph is known
*before* we call the prime test again. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent P R Standard)
open Cut (src snk Col)
open Pulse (Rigid endL endR moved Model Chart A B)
open scoped Matrix
variable {m n : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f p : Fin m → Fin m} {σ : Fin n → Fin m}
    {x y z r t v k l i j : Fin m}
    {s u : K} {F G : Frames m K} {g : Fin m → Cut.Row K}
    {S T : Set (Fin m)}

open Rank2.Prime (first second path)

theorem one_mark (hw : Standard W) (e : H W i j = 0) :
    Pulse.linear W i j k = first W i j k := by
  rw [Pulse.linear,first,e,hw.swap j k]
  ring

theorem three_steps (hw : Standard W) (e : H W i j = 0) :
    path W k k i j + path W i k k j + path W i j k k = P W k k * first W i j k := by
  simp only [path,Pulse.scalar hw,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_apply,smul_eq_mul]
  unfold H at e
  simp only [Matrix.mul_apply,Fin.sum_univ_two,e,hw.skew i k,hw.skew k j,first,H,P,R]
  ring

theorem two_mark (hw : Standard W) (e : H W i j = 0)
    (a : Edge W i k) (b : Edge W j k) :
    second W i j k k = P W k k * first W i j k + Pulse.quad W i j k := by
  have h₁ : path W k i k j = -(W i k).det * H W j k := by
    rw [path,Pulse.adj hw a,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.smul_apply,smul_eq_mul,hw.skew j k,H]
    ring
  have h₂ : path W i k j k = H W i k * (W j k).det := by
    rw [path,Pulse.adj hw b,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,H]
    ring
  rw [second,←three_steps hw e,h₁,h₂,Pulse.quad]
  ring

theorem preserves (hw : Rigid W) (hz : Standard Z) (hm : Pulse.Turn W Z k)
    (e : H W i j = 0) : H Z i j = 0 := by
  obtain ⟨s,u,h⟩ := hm
  by_cases a : H W i k = 0
  · by_cases b : H W j k = 0
    · rw [Pulse.hit h,Pulse.outer hw.standard a b,e,mul_zero,mul_zero]
    apply hz.noEdge
    rw [Pulse.hit h,Pulse.border hw.standard b a,hw.first_zero (hw.standard.noEdge a),
      hw.standard.noEdge e,mul_zero,mul_zero,add_zero,mul_zero,mul_zero]
  by_cases b : H W j k = 0
  · rw [Pulse.hit h,Pulse.border hw.standard a b,hw.first_zero (hw.standard.noEdge b),
      e,mul_zero,mul_zero,add_zero,mul_zero,mul_zero]
  obtain ⟨h₁,h₂⟩ := hw.terms e k
  rw [two_mark hw.standard e a b,h₁,mul_zero,zero_add] at h₂
  rw [Pulse.hit h,Pulse.inner hw.standard a b,e,one_mark hw.standard e,h₁,h₂,
    mul_zero,mul_zero,add_zero,add_zero,mul_zero]

theorem view_standard (σ : Fin n → Fin m) (h : Standard W) : Standard (view W σ) :=
  ⟨fun _ => h.pivot _,fun _ => h.clean _,fun _ => h.loop _,fun _ _ => h.skew _ _,
    fun _ _ => h.rev _ _,fun _ _ => h.opp _ _⟩

theorem Covered.graph (h : Covered W σ v ∅) (ha : Standard W) (hb : Standard Z)
    (hw : Rigid (view W σ)) (hi : Pulse.Includes (view W σ) (view Z σ))
    (hm : Pulse.Turn W Z v) : Edge (view Z σ) = Edge (view W σ) := by
  ext i j
  refine ⟨?_,fun g => hi.edge g⟩
  intro g e
  obtain ⟨t,rfl|h⟩ := h
  · exact g (preserves hw (view_standard σ hb) (view_turn σ hm) e)
  rw [Set.union_empty] at h
  obtain ⟨J,D,q,w,h⟩ := h
  obtain ⟨s,u,a⟩ := hm
  have offsite {i} (e : i ≠ t) : σ i ∈ off σ t := ⟨_,e,rfl⟩
  by_cases x : i = t
  · subst i
    have jn : j ≠ t := fun h => g (by rw [h]; exact (view_standard _ hb).diag _)
    exact g (h.center (offsite jn) e a)
  by_cases y : j = t
  · subst j; exact ((view_standard _ hb).back g)
      (h.center (offsite x) (hw.standard.noEdge e) a)
  exact g (h.outside (offsite x) (offsite y) ha e a)

end Rank2.Internal.Sack
