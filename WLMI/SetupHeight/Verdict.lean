import WLMI.SetupHeight.Proposal

/-! # Executed verifiers on all returned proposals, including invalid ones -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.Setup
open History WeightBits Twin BodyHeight PivotBits.TraceCheck WLMI.Uniform WLMI.Flag Border
variable {r n u v k : ℕ} {Z : Type} {E : Gauss.Rect ℚ r r u}
  {P : MM.Product ℚ r (Dummy.size r n) r v}

theorem judge_sites (z : Full ℚ r n) (q : Box r n)
    (hd : ReviewSites k E P z.1) (hf : ReviewSites k E P z.2.1) :
    OK k (tree (judge (n:=n) E P).program)
      (.prod ((inputLink ℚ r _).repr z) ((witnessLink r _).repr q)) := by
  apply PivotBits.TraceCheck.branch
  · apply PivotBits.TraceCheck.branch
    · exact free rfl
    · apply PivotBits.TraceCheck.seq
      · exact free rfl
      · exact accepts_sites z 0 q hd hf
    · exact free rfl
  · exact free rfl
  · exact free rfl

theorem decode_value {m : ℕ} (d : Fin m) (r : ℕ) (z : SignedPrice m) :
    out (tree (Skin.decodeCode (K:=ℚ) d r).program) ((signRel m).repr z) =
      (witnessLink r m).repr (Skin.decode d r z) :=
  PivotBits.TraceCheck.repr (p:=Skin.decodeCode (K:=ℚ) d r)
    (Twin.Proofs.WLMI.Skin.decodeCode (base (@Eq ℚ)) d r) z

theorem verdict_sites (hr : 0 < r) (z : Full ℚ r n) (l : Link Z Z)
    (a : Z) (y : SignedPrice (Dummy.size r n))
    (hd : ReviewSites k E P z.1) (hf : ReviewSites k E P z.2.1) :
    OK k (tree (verdict (Z:=Z) (n:=n) E hr P).program)
      (.prod (.prod ((inputLink ℚ r _).repr z) (l.repr a)) ((signRel _).repr y)) := by
  apply PivotBits.TraceCheck.seq
  · apply PivotBits.TraceCheck.pair
    · exact free rfl
    · apply PivotBits.TraceCheck.seq
      · exact free rfl
      · exact free (decode_plain _ _)
  · erw [out_pair,out_seq]
    change OK k _ (.prod ((inputLink ℚ r _).repr z)
      (out (tree (Skin.decodeCode (K:=ℚ) (Border.first hr n) r).program) ((signRel _).repr y)))
    rw [decode_value]
    exact judge_sites z _ hd hf

end WLMI.Setup
