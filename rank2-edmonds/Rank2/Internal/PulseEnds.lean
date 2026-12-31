import Rank2.Internal.Pulse

/-! Endpoint and defect identities for the center and its nonneighbors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean)
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k : Fin m}
    {s u x y : K} {F G : Frames m K} {f : Fin m → Row K}

def A (W : Cells m K) (k : Fin m) (s : K) (i : Fin m) := 1+s*R W k i
def B (W : Cells m K) (k : Fin m) (s : K) (i : Fin m) := 1+s*P W i k
def c (W : Cells m K) (k : Fin m) (s : K) := B W k s k

theorem to_snk (e : H W i j = 0) :
    snk * W i j = R W i j • snk := by
  unfold H at e
  ext t p; fin_cases p <;> simp [snk,R,Matrix.mul_apply,Fin.sum_univ_two,e]

theorem to_src (e : H W i j = 0) :
    W i j * src = P W i j • src := by
  unfold H at e
  ext p t; fin_cases p <;> simp [src,P,Matrix.mul_apply,Fin.sum_univ_two,e]

theorem farL (e : H W k i = 0) :
    endL W k s i = A W k s i • snk := by
  rw [endL,to_snk e,smul_smul,A,add_smul,one_smul]

theorem farR (e : H W i k = 0) :
    endR W k s i = B W k s i • src := by
  rw [endR,to_src e,smul_smul,B,add_smul,one_smul]

theorem toL (h : Standard W) (i : Fin m) :
    moved W k s k i = c W k s • W k i := by
  rw [moved,scalar h,Matrix.smul_mul,Matrix.one_mul,smul_smul,c,B,add_smul,one_smul]

theorem toR (h : Standard W) (i : Fin m) :
    moved W k s i k = c W k s • W i k := by
  rw [moved,scalar h,Matrix.mul_smul,Matrix.mul_one,smul_smul,c,B,add_smul,one_smul]

theorem centerL (h : Standard W) (k : Fin m) : endL W k s k = c W k s • snk := by
  rw [farL (show H W k k = 0 from h.loop _),A,c,B,R,P,h.pivot]

theorem centerR (h : Standard W) (k : Fin m) : endR W k s k = c W k s • src :=
  farR (h.loop k)

theorem Model.nonzeroA (hm : Model W Z k s u) (e : H W k i = 0) : A W k s i ≠ 0 := by
  obtain ⟨F,G,f,h⟩ := hm
  intro ha
  have he := h.finish i
  rw [farL e,ha,zero_smul,Matrix.zero_mul] at he
  simpa [snk] using congrArg (fun r : Row K => r () 1) he

theorem Model.nonzeroB (hm : Model W Z k s u) (e : H W i k = 0) : B W k s i ≠ 0 := by
  obtain ⟨F,G,f,h⟩ := hm
  intro ha
  have he := h.start i
  rw [farR e,ha,zero_smul,smul_zero,Matrix.mul_zero] at he
  simpa [src] using congrArg (fun r : Col K => r 0 ()) he

theorem Model.nz (hm : Model W Z k s u) : u ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := hm; exact h.nz

theorem Model.live (hm : Model W Z k s u) (h : Standard W) : c W k s ≠ 0 :=
  hm.nonzeroB (h.loop k)

theorem Model.outgoing (hm : Model W Z k s u) (h : Standard W) (e : H W i k = 0) :
    gap (clean Z) k i * (A W k s i * B W k s i) = c W k s ^ 2 * gap W k i := by
  have ha := hm.nonzeroA (h.noEdge e)
  have hb := hm.nonzeroB e
  obtain ⟨F,G,f,m⟩ := hm
  have hd : moved W k s k k = (c W k s * P W k k) • 1 := by
    rw [toL h,scalar h,smul_smul]
  have he : gap (clean Z) k i =
      c W k s ^ 2 * R W k i / A W k s i -
      (c W k s ^ 2 * P W i k / B W k s i + (c W k s*P W k k - c W k s*P W k k)) := by
    refine m.read_gap ?_ ?_ ?_ ?_
    · rw [centerL h,toL h,farL (h.noEdge e),Matrix.smul_mul,Matrix.mul_smul,
        to_snk (h.noEdge e),smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ ha]
      ring_nf
    · rw [centerR h,toR h,farR e,Matrix.smul_mul,Matrix.mul_smul,
        to_src e,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hb]
      ring_nf
    · rw [hd,Matrix.mul_smul,Matrix.mul_one]
    · rw [hd,Matrix.smul_mul,Matrix.one_mul]
  rw [he,sub_self,add_zero,sub_mul,←mul_assoc,div_mul_cancel₀ _ ha,
    mul_comm (A _ _ _ _),←mul_assoc,div_mul_cancel₀ _ hb,A,B,gap]
  ring

theorem Model.incoming (hm : Model W Z k s u) (h : Standard W) (e : H W i k = 0) :
    gap (clean Z) i k = gap W i k := by
  obtain ⟨F,G,f,m⟩ := hm
  have he : gap (clean Z) i k =
      A W k s i * R W i k - (B W k s i * P W k i +
        ((R W i i + s*R W i k*R W k i) - (P W i i + s*P W i k*P W k i))) := by
    refine m.read_gap ?_ ?_ ?_ ?_
    · rw [farL (h.noEdge e),toR h,centerL h,Matrix.smul_mul,Matrix.mul_smul,to_snk e,
        smul_smul,smul_smul,smul_smul]; ring_nf
    · rw [farR e,toL h,centerR h,Matrix.smul_mul,Matrix.mul_smul,to_src (h.noEdge e),
        smul_smul,smul_smul,smul_smul]; ring_nf
    · rw [moved,farL (h.noEdge e),Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
        ←Matrix.mul_assoc,to_snk e,Matrix.smul_mul,to_snk (h.noEdge e),
        to_snk (show H W i i = 0 from h.loop _)]
      module
    · rw [moved,farR e,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,
        to_src (h.noEdge e),Matrix.mul_smul,to_src e,
        to_src (show H W i i = 0 from h.loop _)]
      module
  rw [he,gap,A,B,show P W i i = R W i i from h.pivot _]
  ring

end Rank2.Internal.Pulse

