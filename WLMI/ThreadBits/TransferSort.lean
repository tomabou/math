import WLMI.ThreadBits.OptionalJet
import WLMI.ColorHeight.Lut

/-! # The concrete descending sort and the permutation back to the parent -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

namespace Transfer
open PivotBits.TraceCheck (plain fork)

theorem arrange (hn : 0 < n) :
    plain (tree (Ordering.arrangeCode (Flag.priority K n) hn).program) = true := by
  apply PivotBits.TraceCheck.cat
  · exact Orders.sort (key:=Flag.priority K n) rfl hn
  · exact fork rfl (Orders.sort (key:=Ordering.indices (K:=K) (n:=n)) rfl hn)

theorem rearranged {a b c d : Twin.Tree} (ha : plain a) (hb : plain b) (hc : plain c) (hd : plain d)
    {e : Twin.Tree} (he : plain e) :
    plain (.seq (.pair (.seq (.seq a b) c) d) e) :=
  PivotBits.TraceCheck.cat (fork (PivotBits.TraceCheck.cat (PivotBits.TraceCheck.cat ha hb) hc) hd) he

theorem dSorted (hn : 0 < n) {p : Flag.Return K n l} (h : SendDense C O j p) :
    SendDense C O j (Flag.sorted hn p) := by
  intro x hx
  let f := desc K hn x.2.2.1
  have hi : O.dIn (Flag.onAsk f x) := ⟨hx.1,ProgramPath.relabel hx.2 f⟩
  have hu := arrange (K:=K) hn
  apply JTrace.follow
  · apply JTrace.carry
    apply JTrace.input _ x (Twin.Proofs.WLMI.Flag.sortIn C.link hn) _ (h _ hi)
    apply C.free
    apply rearranged <;> first | exact hu | rfl
  · intro _
    apply C.free
    apply rearranged <;> first | exact hu | rfl

theorem wSorted (hn : 0 < n) {p : Skin.Return K n r l} (h : SendWide C O j p) :
    SendWide C O j (Split.sorted hn p) := by
  intro x hx
  let f := desc K hn x.2.2.1
  have hi : O.wIn (Split.onAsk f x) := ⟨hx.1,ProgramPath.permute hx.2 f⟩
  have hu := arrange (K:=K) hn
  apply JTrace.follow
  · apply JTrace.carry
    apply JTrace.input _ x (Twin.Proofs.WLMI.Skin.Split.sortIn C.link hn) _ (h _ hi)
    apply C.free
    apply rearranged <;> first | exact hu | rfl
  · intro _
    apply C.free
    apply rearranged <;> first | exact hu | rfl

end Transfer
end WLMI.ThreadBits
