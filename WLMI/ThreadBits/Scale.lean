import WLMI.ThreadBits.Implemented

/-! # Putting the three representations on one input scale -/
noncomputable section
namespace WLMI.ThreadBits
open History Height WLMI.Uniform WLMI.Flag FieldHeight
variable {r n b d l k j : ℕ} {z : Input ℚ r n}

theorem more_table {K I J : Type} [Field K] {g : Gauge K} {X : Matrix I J K}
    (h : Table g X b) (hk : b ≤ k) : Table g X k := by
  obtain ⟨e,he,hs,ht⟩ := h
  exact ⟨e,he,g.mono hk hs,fun i j => g.mono hk (ht i j)⟩

theorem more_letters {K I : Type} [Field K] {g : Gauge K} {X : I → K}
    (h : Letters g X b) (hk : b ≤ k) : Letters g X k := by
  obtain ⟨e,he,hs,ht⟩ := h
  exact ⟨e,he,g.mono hk hs,fun i => g.mono hk (ht i)⟩

def mask_size (r n b : ℕ) := b+b+(r*n+r*n)+1

theorem masked_letters (ha : Table rational (Matrix.of z.1) b)
    (hb : Table rational (Matrix.of z.2.1) b) (a : Uniform.Coins r n) (l : ℕ) :
    Letters rational (letter (randomWord l z a)) (l*mask_size r n b+l) := by
  have hm : Letters rational (readAll z) (b+b) := by
    obtain ⟨e,he,he',hv⟩ :=
      ((PivotBits.joint_cells _).mpr ha).both ((PivotBits.joint_cells _).mpr hb)
    refine ⟨e,he,he',fun i => hv _ ?_⟩
    unfold readAll Half.join
    cases finSumFinEquiv.symm i with
    | inl j => exact .inl ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
    | inr j => exact .inr ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
  unfold randomWord nudge
  split
  · exact more_letters (Letters.radix l) (Nat.le_add_left ..)
  · apply more_letters (hm.subsetPowers a l)
    simp only [rational,mask_size,add_zero,Nat.mul_succ]
    omega

end WLMI.ThreadBits
