import Rank2.Internal.Cord

/-! Moving a dormant point preserves the entire graph on representatives,
and all defects off its representative. -/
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

variable {J D : Mat2 K} {q : Col K} {w : Cut.Row K}
namespace Strip
variable (h : Strip W v y S J D q w)
include h

theorem low_move (hi : i ∈ S) (hj : j ∈ S) (e : H W i j = 0) :
    endL W v s i * moved W v s i j =
      (R W i j + s * R W i v * R W v i) • endL W v s j := by
  rw [moved,Pulse.farL (h.out hi),Pulse.farL (h.out hj),Matrix.smul_mul,
    Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,Pulse.to_snk (h.into hi),
    Matrix.smul_mul,Pulse.to_snk (h.out hj),Pulse.to_snk e,A,A,h.low hj hi]
  module

theorem high_move (hi : i ∈ S) (hj : j ∈ S) (e : H W j i = 0) :
    moved W v s j i * endR W v s i =
      (P W j i + s * P W i v * P W v i) • endR W v s j := by
  rw [moved,Pulse.farR (h.into hi),Pulse.farR (h.into hj),Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,Pulse.to_src (h.out hi),
    Matrix.mul_smul,Pulse.to_src (h.into hj),Pulse.to_src e,B,B,h.high hj hi]
  module

theorem gap_eq (hi : i ∈ S) (hj : j ∈ S) (hw : Standard W) (hz : Standard Z)
    (hm : Model W Z v s u) :
    gap Z i j = gap W i j := by
  by_cases e : H W i j = 0
  · obtain ⟨F,G,g,hh⟩ := hm
    have he := hh.read_gap (h.low_move hi hj e) (h.high_move hi hj (hw.noEdge e))
      (h.low_move hi hi (hw.loop _)) (h.high_move hi hi (hw.loop _))
    rw [Pulse.clean_eq hz,show P W i i = R W i i from hw.pivot i] at he
    rw [he,gap]
    ring
  · rw [hw.nogap e,hz.nogap (hm.outer hw (h.into hi) (h.into hj) e)]

theorem exposed (hi : i ∈ S) (e : H W y i = 0) :
    moved W v s y i * endR W v s i =
      (B W v s i * P W y i) • endR W v s y := by
  rw [moved,Pulse.farR (h.into hi),Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc,Pulse.to_src (h.out hi),Pulse.to_src e,
    Matrix.mul_smul,h.agree hi e,endR]
  module

theorem center (hi : i ∈ S) (e : H W y i = 0) (hm : Model W Z v s u) :
    H Z y i = 0 := by
  have hp : endL W v s y * endR W v s y = 0 := by
    obtain ⟨F,G,g,hh⟩ := hm
    have hx : endL W v s y * (u • endR W v s y) = 0 := by
      rw [←hh.right,←Matrix.mul_assoc,hh.finish]; ext; simp [snk,src,Matrix.mul_apply]
    rw [Matrix.mul_smul] at hx
    exact (smul_eq_zero.mp hx).resolve_left hh.nz
  rw [Pulse.hit hm,Pulse.value,Matrix.mul_assoc,h.exposed hi e,Matrix.mul_smul,hp,smul_zero]
  simp

theorem outside (hi : i ∈ S) (hj : j ∈ S) (hw : Standard W) (e : H W i j = 0)
    (hm : Model W Z v s u) :
    H Z i j = 0 := by
  rw [Pulse.hit hm,Pulse.outer hw (h.into hi) (h.into hj),e,mul_zero,mul_zero]

end Strip
end Rank2.Internal.Sack
