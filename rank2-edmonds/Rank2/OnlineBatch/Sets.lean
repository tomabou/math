import Rank2.OnlineBatch.Pull
import Rank2.Large.SetOps
import Rank2.Auto.Emit

/-! Online set algebra. The ordered source scans are implemented as
linear visits and sorting, including both reads and exclusions. -/
set_option autoImplicit false
namespace Rank2.Online
open Large PutMask
variable {A : Wire} {I : Type} {c : ℕ} [Fintype I] [Address I] [Listing I] [DecidableEq I]

namespace EC
@[macro_inline] def setup (S T : Finset I) (hc : Listing.fee I+3 ≤ c := by decide) :
    EC (PutMask.setup (W:=A) S T) c (2*Listing.fee I+7) :=
  ((buildSet S hc).pair (buildSet T hc)).mono le_rfl (by omega)

@[macro_inline] def present (i : I) (hc : 2 ≤ c := by decide) :
    EC (PutMask.both i) c 0 := by emit_ec

@[macro_inline] def omitted (i : I) (hc : 2 ≤ c := by decide) :
    EC (PutMask.omitted i) c 0 := by emit_ec

@[macro_inline] def either (i : I) (hc : 2 ≤ c := by decide) :
    EC (PutMask.either i) c 0 := by emit_ec

@[macro_inline] def differenceSize (S T : Finset I) (hc : Listing.fee I+3 ≤ c := by decide) :
    EC (PutMask.differenceSize (W:=A) S T) c (3*Listing.fee I+9) :=
  ((setup S T hc).seq (countAll (p:=PutMask.omitted) (fun i => omitted i (by omega))
    (by omega))).mono le_rfl (by omega)
end EC

namespace EF
@[macro_inline] def intersect (S T : Finset I) (hc : Listing.fee I+4 ≤ c := by decide) :
    EF (PutMask.intersect (W:=A) S T) c (3*Listing.fee I+16) :=
  ((collectSet (p:=PutMask.both) (fun i => EC.present i (by omega)) (by omega)).runOn
    (EC.setup S T (by omega))).mono le_rfl (by omega)

@[macro_inline] def union (S T : Finset I) (hc : Listing.fee I+4 ≤ c := by decide) :
    EF (PutMask.union (W:=A) S T) c (3*Listing.fee I+16) :=
  ((collectSet (p:=PutMask.either) (fun i => EC.either i (by omega)) (by omega)).runOn
    (EC.setup S T (by omega))).mono le_rfl (by omega)

@[macro_inline] def difference (S T : Finset I) (hc : Listing.fee I+4 ≤ c := by decide) :
    EF (PutMask.difference (W:=A) S T) c (3*Listing.fee I+16) :=
  ((collectAll (p:=PutMask.omitted) (fun i => EC.omitted i (by omega)) (by omega)).runOn
    (EC.setup S T (by omega))).mono le_rfl (by omega)

end EF
end Rank2.Online
