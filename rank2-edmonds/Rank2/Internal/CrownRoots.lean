import Rank2.Internal.CrownGraph

/-! The center is unnecessary in the path case.  The mixed equation
at the two ends, cleared by the outer edge, evaluates the characteristic
polynomial of an inner block at one of the two scalar labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Rank2.Internal.Star
open Rank2.Prime (clean H P Q R Edge gap Far Full Locked Silent fourth sigma scale_sigma)
variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {k i j p q : Fin m}
    {s : Support m}

namespace Chart
variable (hc : Chart W k) (h : Paint (leaf W k) (leaves k))
    (hi : i ∈ leaves k) (hj : j ∈ leaves k) (hp : p ∈ leaves k) (hq : q ∈ leaves k)
    (he : Path4 (leaf W k) i j p q)
    (hv : Silent (clean W) s)
    (wi : s i = true) (wj : s j = true) (wp : s p = true) (wq : s q = true)

include hc h hi hj

theorem edge (hr : Color (leaf W k) true i j) : Edge (clean W) i j := by
  rw [Edge,H,Rank2.Prime.clean_H]
  exact (hc.red_iff h.toSound hi hj).mp hr

theorem lock (hb : Color (leaf W k) false i j) : Locked (clean W) i j := by
  have hn : Far (clean W) i j := by
    refine ⟨hb.ne (h.scalar _ hi),?_⟩
    by_contra e
    rw [H,Rank2.Prime.clean_H] at e
    exact hb.excludes (h.proper _ hi _ hj) (hc.red hi hj e)
  exact .inl (fun he => hc.offedge hn (by simpa [defect,gap,P,R] using he))

include hp hq he hv wi wj wp wq

theorem mixed : fourth (clean W) i q j p = 0 := by
  have a := hc.lock h hi hp he.ip
  have b := hc.lock h hj hq he.jq
  exact hv.fourth_zero wi wq wj wp (hc.lock h hi hq he.iq)
    (hc.edge h hi hj he.ij) (hc.edge h hp hq he.pq)
    (hv.standard.absent a) (hv.standard.absent b)
    (hv.first_zero wi wp wj a) (hv.first_zero wj wq wp b)
    (hv.first_zero wp wi wj a.symm) (hv.first_zero wq wj wp b.symm)

set_option maxHeartbeats 900000 in
theorem root :
    Root (leaf W k i j) (diag (leaf W k i q)) := by
  let M := leaf W k i j
  let c := diag (leaf W k i q)
  have h₁ := h.forced hi hp hj he.ip he.ij he.pj
  have h₃ := h.forced hp hq hi he.pq he.ip.rev he.iq.rev
  have h₄ := h.forced hi hj hq he.ij he.iq he.jq
  have hd : leaf W k j p = M.adjugate :=
    (he.pj.adj (h.proper _ hp _ hj)).trans (congrArg Matrix.adjugate h₁.1.symm)
  have hf : leaf W k i q = c • 1 := ((h.proper _ hi _ hq).blue he.iq).1.eq
  have ha := hc.mixed h hi hj hp hq he hv wi wj wp wq
  have hb := scale_sigma (hc.edge h hi hj he.ij) q
  rw [fourth,hc.upper hi hq,hc.upper hi hp,hc.upper hj hq,hc.upper hj hp,
    hc.rhs hj hq,hc.rhs hj hp,h₃.2,← h₄.1,hf,hd] at ha
  rw [H,Rank2.Prime.clean_H,hc.raw hi hj,hc.rhs hi hq,hc.rhs hi hj,hf] at hb
  simp [Matrix.adjugate_fin_two] at ha hb
  change Root M c
  unfold Root
  rw [Matrix.trace_fin_two,Matrix.det_fin_two]
  apply mul_left_cancel₀ (hc.full i hi)
  dsimp [M] at *
  linear_combination W i k 1 0 * leaf W k i j 1 0 * ha -
    (c - leaf W k i j 0 0 - W p k 0 0 * leaf W k i j 1 0) * hb

theorem spectrum :
    Spectrum (leaf W k i j) (diag (leaf W k i q)) (diag (leaf W k q i)) := by
  have rev : Path4 (leaf W k) q p j i :=
    ⟨he.pq.rev,he.pj.rev,he.ij.rev,he.jq.rev,he.iq.rev,he.ip.rev⟩
  have hd := hc.root h hq hp hj hi rev hv wq wp wj wi
  have h₁ := h.forced hi hp hj he.ip he.ij he.pj
  have h₂ := h.forced hj hq hp he.jq he.pj.rev he.pq.rev
  have ht : leaf W k p q = leaf W k i j := h₂.2.symm.trans h₁.1.symm
  rw [he.pq.adj (h.proper _ hp _ hq),ht] at hd
  exact roots (hc.root h hi hj hp hq he hv wi wj wp wq) (by simpa only [adj_adj] using hd.adj)
    (he.iq.diff (h.proper _ hi _ hq))

end Chart
end Rank2.Internal.Crown

