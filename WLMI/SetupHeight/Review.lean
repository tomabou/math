import WLMI.SetupHeight.Stopped
import WLMI.SetupHeight.TallOperations
import WLMI.PivotBits.FallbackVerify

/-!
# The two verification calls, on arbitrary proposed labels and prices

All nonlinear instructions belong to the eliminations or the products
on the two reassembled dictionaries. The label vectors need not be
injective. None of the premises depends on the proposed prices.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.Setup
open History WeightBits Twin BodyHeight PivotBits.TraceCheck TallBits
variable {r n u v k : ℕ} {E : Gauss.Rect ℚ r r u} {P : MM.Product ℚ r n r v}

structure ReviewSites (k : ℕ) (E : Gauss.Rect ℚ r r u) (P : MM.Product ℚ r n r v)
    (A : Tab ℚ r n) : Prop where
  typed : Twin.Program eqQ (matLink r r) (matLink r r) E.code.program E.code.program
  elim : ∀ a, OK k (tree E.code.program) (encoded (Fast.dress A a))
  mul : ∀ a, OK k (tree P.program) (.prod (encoded (E.inv (Fast.dress A a))) (encoded A))

theorem dress_value (A : Tab ℚ r n) (a : Lab r n) :
    out (tree (Fast.dressCode (K:=ℚ) (r:=r) (n:=n)).program)
      (.prod (encoded A) ((lab r n).repr a)) = encoded (Fast.dress A a) :=
  build_out (I:=Twin.pair (matLink r n) (lab r n)) (J:=matLink r r)
    Fast.dressCode (Twin.Proofs.WLMI.Fast.dressCode eqQ) (A,a)

theorem ReviewSites.refresh {A : Tab ℚ r n} (h : ReviewSites k E P A) (a : Lab r n) :
    OK k (tree (Fast.refreshCode E P).program) (.prod (encoded A) ((lab r n).repr a)) := by
  apply PivotBits.TraceCheck.pair
  · apply PivotBits.TraceCheck.seq
    · apply PivotBits.TraceCheck.pair
      · apply PivotBits.TraceCheck.seq
        · exact PivotBits.TraceCheck.free rfl
        · erw [dress_value]
          exact h.elim a
      · exact PivotBits.TraceCheck.free rfl
    · erw [out_pair,out_seq,dress_value]
      rw [show out (tree E.code.program) (encoded (Fast.dress A a)) =
        encoded (E.inv (Fast.dress A a)) from build_out E.code h.typed _]
      exact h.mul a
  · exact PivotBits.TraceCheck.free rfl

abbrev witnessLink (r n : ℕ) : Link (Offer.Witness r n) (Offer.Witness r n) :=
  Twin.pair (Twin.pair (lab r n) (lab r n)) (costs r)

theorem accepts_sites (z : Input ℚ r n) (eps : ℝ) (q : Offer.Witness r n)
    (hd : ReviewSites k E P z.1) (hf : ReviewSites k E P z.2.1) :
    OK k (tree (Offer.acceptsCode E P).program)
      (.prod ((inputLink ℚ r n).repr z) (.prod (.real eps) ((witnessLink r n).repr q))) := by
  apply PivotBits.TraceCheck.seq
  · apply PivotBits.TraceCheck.pair
    · apply PivotBits.TraceCheck.pair
      · apply PivotBits.TraceCheck.seq
        · exact PivotBits.TraceCheck.free rfl
        · exact hd.refresh q.1.1
      · apply PivotBits.TraceCheck.seq
        · exact PivotBits.TraceCheck.free rfl
        · exact hf.refresh q.1.2
    · exact PivotBits.TraceCheck.free rfl
  · exact PivotBits.TraceCheck.free rfl

end WLMI.Setup
