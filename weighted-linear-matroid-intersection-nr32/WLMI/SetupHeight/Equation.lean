import WLMI.SetupHeight.Letters

/-! # The two coefficient encodings used by the companion-matrix implementation -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV WLMI.Uniform WLMI.Flag
variable {r n k d l : ℕ} {x : V}

theorem adjust_bound (hk : 2 ≤ k) :
    OK k (tree (adjustCode (K:=ℚ)).program) x := by
  apply PivotBits.TraceCheck.branch
  · exact free rfl
  · exact free rfl
  apply PivotBits.TraceCheck.seq
  · apply PivotBits.TraceCheck.pair
    · apply times
      · rfl
      · exact free rfl
      · change magnitude ((1:ℚ)+1+(1+1)) ≤ 2^k
        exact (show magnitude ((1:ℚ)+1+(1+1)) ≤ 2^2 by rw [show (1:ℚ)+1+(1+1)=4 by norm_num]; decide).trans
          (Nat.pow_le_pow_right (by decide) hk)
    exact free rfl
  exact free rfl

theorem ticket_bound (d : ℕ) (hk : 2 ≤ k) :
    OK k (tree (equationCode (K:=ℚ) d).program) x := by
  apply PivotBits.TraceCheck.seq
  · exact free rfl
  apply PivotBits.TraceCheck.table
  intro i
  apply PivotBits.TraceCheck.table
  intro j
  apply PivotBits.TraceCheck.branch
  · exact free rfl
  · exact PivotBits.TraceCheck.seq (free rfl) (adjust_bound hk)
  exact free rfl

theorem inject_bound (d : ℕ) (hx : Small k x) :
    OK k (tree (injectCode (T:=ℚ) d).program) x := by
  apply PivotBits.TraceCheck.table
  intro i
  exact times rfl (free rfl) hx

theorem map_bound (r n d : ℕ) (hx : Cells k x) :
    OK k (tree (mapTableCode (K:=ℚ) (r:=r) (n:=n) d).program) x := by
  apply PivotBits.TraceCheck.table
  intro i
  apply PivotBits.TraceCheck.table
  intro j
  apply PivotBits.TraceCheck.seq
  · exact free rfl
  apply inject_bound
  apply PivotBits.TraceCheck.cell
  exact hx

theorem record_bound (d l : ℕ) (z : Input ℚ r n)
    (ha : Height.Table Height.rational (Matrix.of z.1) k)
    (hb : Height.Table Height.rational (Matrix.of z.2.1) k) :
    OK k (tree (recordCode (K:=ℚ) (r:=r) (n:=n) d l).program) ((inputLink ℚ r n).repr z) := by
  apply PivotBits.TraceCheck.pair
  · exact free rfl
  apply PivotBits.TraceCheck.pair
  · exact PivotBits.TraceCheck.seq (free rfl) (map_bound _ _ _ (encoded ha))
  apply PivotBits.TraceCheck.pair
  · exact PivotBits.TraceCheck.seq (free rfl) (map_bound _ _ _ (encoded hb))
  exact free rfl

theorem prepare_bound (d l : ℕ) (z : Input ℚ r n) (a : Roll d)
    (ha : Height.Table Height.rational (Matrix.of z.1) k)
    (hb : Height.Table Height.rational (Matrix.of z.2.1) k)
    (hk : 2 ≤ k) :
    OK k (tree (prepareCode (K:=ℚ) (r:=r) (n:=n) d l).program)
      (.prod ((inputLink ℚ r n).repr z) ((rollRel d).repr a)) :=
  PivotBits.TraceCheck.pair (PivotBits.TraceCheck.seq (free rfl) (record_bound d l z ha hb))
    (PivotBits.TraceCheck.seq (free rfl) (ticket_bound d hk))

end WLMI.Setup
