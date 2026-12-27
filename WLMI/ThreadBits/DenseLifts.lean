import WLMI.ThreadBits.DenseTerms

/-! # Selection and lifting of every dense child, on the actual code -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

namespace DenseTerms
variable (H : DenseTerms C O F M S j i)
    (h : Pool F M S n J u U W) (hn : n ≤ i)
include H hn

theorem answer (hd : d+1 ≤ 6) :
    SendDense C O j ((h.respond hd).program (world K)) := by
  dsimp only [Pool.respond]
  apply dAdaptive
  intro s hp hs
  dsimp only [Flag.CutBound.weaken]
  apply dCompiled H.laws H.roots
  · exact Dense.glass C H.laws F h.positive h.small _
  · exact H.transfer _ hn
  · exact H.shift _
  · exact H.error _
  · exact H.digits hp (hs.trans hn) (h.cheaper hp hs).logarithm (d:=0) (by decide)

theorem begin (hd : d+1 ≤ 6) (hk : k ≤ n)
    (hs : 0 < k → Tiers.Solves (startSize n k J) J d W)
    (ht : ∀ hk, SolvedDense C O j i ((hs hk).program (world K))) :
    DenseOpening C O j ((h.beginning hd hk hs).opening.program (world K)) := by
  cases k with
  | zero =>
    apply dBase (P:=policy J (d+1)) (fun o => h.ff (K:=o.El) 0 hk) (by together [])
    exact H.fitter _ _ _ _ hn
  | succ k =>
    have hj := h.logarithm
    have hf := fits (show n ≤ 2^J by omega) hd (show d < d+1 by omega)
    have h₀ : startSize n (k+1) J ≤ n := min_le_left ..

    let hc := Flag.CallBound.lift (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together [])
      h.positive (sample_large hj) hf h₀
    apply dOpen (fun o => h.ff (K:=o.El) (k+1) hk) (by together []) hc
    · exact H.fitter _ _ _ _ hn
    · exact O.dCompiled (o:=world K) (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together [])
        h.positive (sample_large hj) hf h₀
    · exact dCompiled H.laws H.roots (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together [])
        h.positive (sample_large hj) hf h₀ (Dense.glass C H.laws F h.positive h.small _)
        (H.transfer _ hn) (H.shift _) (H.error _) (ht (by omega))

end DenseTerms
end WLMI.ThreadBits
