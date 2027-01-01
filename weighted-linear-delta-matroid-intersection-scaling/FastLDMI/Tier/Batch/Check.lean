import FastLDMI.Tier.Batch.Gather

/-! # Every gathered frame contains exactly the current component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


section
omit [DecidableEq V] [Field K]
theorem reuse_val (e : Y.read h = some w) :
    (reuse Y h (l,f,b,c)).val = some ⟨w,some f,Y.under h,l⟩ := by
  simp only [reuse,bind_val,prior,diskAt,ref_val,Pulse.read,e]
  rfl
end

variable [DecidableEq K]

theorem start_fork (d : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l f b c) :
    (gather d x).val h =
      (visit d h x.group (x.bins h) x.q (l,f,b,c) 1 0 ∅).val := by
  rw [gather_val]
  simp only [start,bind_val,ref_val,Pulse.read,bit,test_val,decide_eq_true_eq,y,if_true,p]
  rfl

theorem gather_none (d : Axis V) (n : h ∉ x.roots) : (gather d x).val h = none := by
  rw [gather_val]
  simp [start,bit,n,test_val]

theorem gather_frame (d : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l f b c)
    (z : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (m : ∀ i, x.part h i → P₁.mate i = P.mate i)
    (a : ∀ i, x.part h i → P₁.pay i = P.pay i)
    (r : ∀ i, x.part h i → P₁.offset i = P.offset i)
    (g : ∀ i, x.part h i → ¬P₁.visible i) :
    ∃ v, (gather d x).val h = some v ∧ v.length = l ∧
      ∃ P₀ A N, File P₁ P₀ v.under (x.part h) h x.q M l (v.collect h) A N := by
  rw [start_fork d y p,visit,bind_val,test_val]
  split
  · rename_i b₀
    obtain ⟨w,P₀,A,N,t,k⟩ := z.separate p ((detect_correct ..).mp b₀)
    rw [reuse_val t.entry]
    refine ⟨_,rfl,rfl,P₀,A,N,?_⟩
    have u := t.file k
    exact u.rebook m a r g
  rename_i n
  obtain ⟨N,w,k⟩ := z.regular p (mt (detect_correct ..).mpr n)
  refine ⟨_,rfl,rfl,P,M,N,?_⟩
  exact w.file k m a r g

end
end FastLDMI.Tier.Batch
