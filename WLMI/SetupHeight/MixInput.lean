import WLMI.FieldHeight.Sampling

/-! # A common denominator for a masked sum, its increment and its adjusted value -/
noncomputable section
namespace WLMI.Setup
open History Height WLMI.Uniform WLMI.Flag
variable {r n k b : ℕ} {z : Input ℚ r n}

theorem short_fraction {d x : ℚ} (hd : d ≠ 0)
    (hs : rational.short k d) (hx : rational.short k (d*x)) :
    magnitude x ≤ 2^k := by
  let M : Matrix Unit Unit ℚ := Matrix.of fun _ _ => x
  have h : Table rational M k := ⟨d,hd,hs,fun _ _ => hx⟩
  exact magnitude_le.mpr ((rational_table M |>.mp h).reduced () ())

theorem mix_small (ha : Table rational (Matrix.of z.1) b)
    (hb : Table rational (Matrix.of z.2.1) b) (a : WLMI.Uniform.Coins r n)
    (hk : b+b+(r*n+r*n)+1 ≤ k) :
    let x := mix (readAll z) a
    magnitude x ≤ 2^k ∧ magnitude (x+1) ≤ 2^k ∧ magnitude (nudge x) ≤ 2^k := by
  have hm : Letters rational (readAll z) (b+b) := by
    obtain ⟨e,he,he',hv⟩ :=
      ((PivotBits.joint_cells _).mpr ha).both ((PivotBits.joint_cells _).mpr hb)
    refine ⟨e,he,he',fun i => hv _ ?_⟩
    unfold readAll Half.join
    cases finSumFinEquiv.symm i with
    | inl j => exact .inl ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
    | inr j => exact .inr ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
  obtain ⟨d,hd,hs,hx⟩ := hm.mask a
  have hn : b+b+(r*n+r*n) ≤ k := by omega
  have hh : magnitude (mix (readAll z) a) ≤ 2^k :=
    short_fraction hd (rational.mono hn hs) (rational.mono hn hx)
  refine ⟨hh,short_fraction hd (rational.mono hn hs) ?_,?_⟩
  · rw [mul_add,mul_one]
    exact rational.mono hk (rational.plus hx hs)
  · unfold nudge
    split
    · exact (show magnitude (2:ℚ) ≤ 2^1 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact hh

end WLMI.Setup
