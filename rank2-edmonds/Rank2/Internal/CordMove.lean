import Rank2.Internal.Cord

/-! Shifting an external vertex preserves the singular row and column
representation. The proof tolerates arbitrary choices of charts. -/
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

theorem common (a : Chart W Z k s u F G g) (i : Fin m) :
    G i * endR W k s i = u⁻¹ • src := by
  rw [←a.start i,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ a.nz,one_smul]

namespace Strip
variable (h : Strip W v y S J D q w)
include h

theorem moved_up (hk : k ∈ S) (hi : i ∈ S) :
    moved W k s v i = J * moved W k s y i + q * endL W k s i := by
  rw [moved,moved,endL,h.up i hi,h.up k hk]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc,smul_add]
  abel

theorem moved_down (hk : k ∈ S) (hi : i ∈ S) :
    moved W k s i v = moved W k s i y * D + endR W k s i * w := by
  rw [moved,moved,endR,h.down i hi,h.down k hk]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_assoc,smul_add]
  abel

theorem input (hk : k ∈ S) : J * endR W k s y = endR W k s v := by
  have hz : (snk : Cut.Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [endR,endR,Matrix.mul_add,h.start,Matrix.mul_smul,h.up k hk,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hz,Matrix.mul_zero,add_zero]

theorem output (hk : k ∈ S) : endL W k s y * D = endL W k s v := by
  have hz : (snk : Cut.Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [endL,endL,Matrix.add_mul,h.finish,Matrix.smul_mul,h.down k hk,
    Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,hz,Matrix.zero_mul,add_zero]

theorem moved_start (hk : k ∈ S) (a : Chart W Z k s u F G g) :
    G v * J * F y * (src : Col K) = src := by
  rw [Matrix.mul_assoc,a.right,Matrix.mul_assoc,Matrix.mul_smul,h.input hk,a.start]

theorem moved_left (hk : k ∈ S) (a : Chart W Z k s u F G g) :
    (snk : Cut.Row K) * (G v * J * F y) = 0 := by
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,a.left,Pulse.farL (h.into hk),
    Matrix.smul_mul,h.left,smul_zero,Matrix.zero_mul]

theorem moved_finish (hk : k ∈ S) (a : Chart W Z k s u F G g) :
    (snk : Cut.Row K) * (G y * D * F v) = snk := by
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,a.left,h.output hk,a.finish]

theorem moved_right (hk : k ∈ S) (a : Chart W Z k s u F G g) :
    G y * D * F v * (src : Col K) = 0 := by
  rw [Matrix.mul_assoc,a.right,Matrix.mul_assoc,Pulse.farR (h.out hk),
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,h.right,smul_zero,Matrix.mul_zero,smul_zero]

theorem chart_up (hk : k ∈ S) (a : Chart W Z k s u F G g) (hi : i ∈ S) :
    Z v i = G v * J * F y * Z y i + G v * q * snk := by
  rw [a.change,a.change,h.moved_up hk hi,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,←Matrix.mul_assoc _ src,
    h.moved_start hk a,Matrix.mul_assoc (G v) q,←Matrix.mul_assoc _ q,Matrix.mul_assoc _ _ (F i)]
  simp only [Matrix.mul_assoc,a.finish]
  rw [←Matrix.mul_assoc (F y),a.inv,Matrix.one_mul]
  abel

theorem chart_down (hk : k ∈ S) (a : Chart W Z k s u F G g) (hi : i ∈ S) :
    Z i v = Z i y * (G y * D * F v) +
      src * (u⁻¹ • (w * F v) + g v - g y * (G y * D * F v)) := by
  rw [a.change,a.change,h.moved_down hk hi,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc _ (endR _ _ _ _),
    common a,Matrix.smul_mul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (F y),a.inv,Matrix.one_mul]
  abel

end Strip

theorem Cord.move (h : Cord W v y S) (hk : k ∈ S) (hm : Pulse.Turn W Z k) :
    Cord Z v y S := by
  obtain ⟨J,D,q,w,h⟩ := h
  obtain ⟨s,u,F,G,g,a⟩ := hm
  exact ⟨_,_,_,_,h.moved_start hk a,h.moved_left hk a,h.moved_finish hk a,
    h.moved_right hk a,fun _ hi => h.chart_up hk a hi,fun _ hi => h.chart_down hk a hi⟩

end Rank2.Internal.Sack
