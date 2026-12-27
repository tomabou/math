import WLMI.SetupHeight.GateCalls
import WLMI.FieldHeight.Extension
import WLMI.FieldHeight.Conditions

/-! # A joint numerical bound on all coordinates of any one operand -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.Height WLMI.FieldHeight
open WLMI.Uniform WLMI.Uniform.Rational WLMI.Scalar
variable {r n d D b k : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E]
    {S : ℚ → Prop}

theorem denom_short {x : ℚ} (h : WeightBits.AtDen D b x) :
    rational.short b ((D:ℚ)*x) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z,?_,(mul_comm ..).trans he⟩
  have hv := Int.ofNat_le.mpr hz
  simpa using hv

theorem numeric {P : ℚ → Prop} (h : PivotBits.Joint (syntaxGauge S) P k)
    (hd : 0 < D) (hb : D ≤ 2^b) (hs : ∀ x, S x → WeightBits.AtDen D b x) :
    PivotBits.Joint rational P ((b+1)*k) := by
  obtain ⟨e,he,he',hx⟩ := h
  refine ⟨(↑(D^k : ℕ) : ℚ)*e,mul_ne_zero (by positivity) he,
    denom_short (Expression.cleared he' hb hs),fun x h => ?_⟩
  rw [mul_assoc]
  exact denom_short (Expression.cleared (hx _ h) hb hs)

variable [NeZero d] (p : Generator ℚ E c)

theorem bounded_data {P : FieldVec p.b → Prop} {x : FieldVec p.b}
    (h : PivotBits.Joint (arrayGauge S p) P k) (hx : P x)
    (hd : 0 < D) (hb : D ≤ 2^b) (hs : ∀ x, S x → WeightBits.AtDen D b x) :
    Bounded d ((b+1)*expanded d k) (raw (load x)) := by
  let M : Matrix Unit Unit (FieldVec p.b) := Matrix.of fun _ _ => x
  have hm : Table (arrayGauge S p) M k := by
    apply (PivotBits.joint_cells _).mp
    apply h.sub
    rintro z ⟨i,j,rfl⟩
    exact hx
  refine ⟨_,rfl,numeric ?_ hd hb hs⟩
  apply ((PivotBits.joint_cells _).mpr (FieldHeight.decode hm)).sub
  rintro z ⟨i,rfl⟩
  exact ⟨i,((),()),rfl⟩

theorem bounded_source (A B : Tab ℚ r n) {P : FieldVec p.b → Prop} {x : FieldVec p.b}
    (h : PivotBits.Joint (arrayGauge (Source A B) p) P k) (hx : P x) :
    Bounded d ((matrixBits A B+1)*expanded d k) (raw (load x)) := by
  obtain ⟨D,hd,hb,hs⟩ := matrix_common A B
  exact bounded_data p h hx hd hb hs

end WLMI.GateBits
end
