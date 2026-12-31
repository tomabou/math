import Rank2.Forest.ExposureFour

/-! Defect derivative on three independent sites, retaining
diagonal feedback in the shifted output. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


open Internal.Pulse (A B Model farL farR to_snk to_src)

def spread (W : Cells m K) (x u t : Fin m) :=
  gap W x u * (R W u t - R W u x) + gap W u x * (R W x t - P W u x)

theorem shifted_gap {Z : Cells m K} {z c : K} (hm : Model W Z x z c)
    (hw : Standard W) (hu : H W x u = 0) (ht : H W x t = 0) (he : H W u t = 0)
    (hu' : gap W u t = 0) (ht' : gap W x t = 0) :
    gap (clean Z) u t * A W x z t = z * spread W x u t := by
  have ha := hm.nonzeroA ht
  have hb := hm.nonzeroB (hw.noEdge ht)
  obtain ⟨X,Y,f,h⟩ := hm
  have hf : gap (clean Z) u t =
      A W x z u * (R W u t + z*R W u x*R W x t) / A W x z t -
      (B W x z u * (P W t u + z*P W t x*P W x u) / B W x z t +
      ((R W u u + z*R W u x*R W x u) - (P W u u + z*P W u x*P W x u))) := by
    refine h.read_gap ?_ ?_ ?_ ?_
    · rw [farL hu,farL ht,Pulse.moved,smul_smul,div_mul_cancel₀ _ ha,Matrix.smul_mul,
        Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,to_snk he,to_snk (hw.noEdge hu),
        Matrix.smul_mul,to_snk ht]
      module
    · rw [farR (hw.noEdge hu),farR (hw.noEdge ht),Pulse.moved,smul_smul,
        div_mul_cancel₀ _ hb,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
        Matrix.mul_assoc,to_src (hw.noEdge he),to_src hu,Matrix.mul_smul,to_src (hw.noEdge ht)]
      module
    · rw [farL hu,Pulse.moved,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
        ←Matrix.mul_assoc,to_snk (hw.noEdge hu),Matrix.smul_mul,to_snk hu,to_snk (hw.diag _)]
      module
    · rw [farR (hw.noEdge hu),Pulse.moved,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
        Matrix.mul_assoc,to_src hu,Matrix.mul_smul,to_src (hw.noEdge hu),to_src (hw.diag _)]
      module
  have hba : B W x z t = A W x z t := by rw [A,B,sub_eq_zero.mp ht']
  rw [hf,hba,sub_mul,add_mul,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ ha,
    hw.same,spread,gap,gap,A,A,B,sub_eq_zero.mp hu',sub_eq_zero.mp ht']
  ring

end Rank2.Expose

