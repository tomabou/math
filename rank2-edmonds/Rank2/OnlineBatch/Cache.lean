import Rank2.OnlineBatch.Sets
import Rank2.Large.Append

/-! The delayed rank-one tape. Every buffered term and every access
to a stored row is reached in the same order as in the source program. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {I J : Type} {s c : ℕ} [Fintype I] [Fintype J]
  [Address I] [Address J] [Listing I] [Listing J]

@[macro_inline] def cacheEntry (s : ℕ) (i : I) (j : J) (hc : 12 ≤ c := by decide) :
    EC (Cache.entry s i j) c 0 := by emit_ec

@[macro_inline] def cacheInit (s : ℕ) (hc : fee I+fee J+12 ≤ c := by decide) :
    EC (Cache.init (I:=I) (J:=J) s) c 12 := by emit_ec

@[macro_inline] def cacheStore (a : Fin s) (hc : 12 ≤ c := by decide) :
    EC (Cache.store (I:=I) (J:=J) a) c 8 := by emit_ec

@[macro_inline] def cacheFlush {m : MM.Product I J (Fin s)} (e : EC m c 0)
    (hc : fee I+fee J+12 ≤ c := by decide) :
    EC (Cache.flush m) c (2*fee I+32) := by emit_ec [e,@cacheInit]

@[macro_inline] def cacheAppend {m : MM.Product I J (Fin s)} (e : EC m c 0)
    (k : ℕ) (hc : 2*fee I+fee J+64 ≤ c := by decide) :
    EC (Cache.append m k) c 2 := by emit_ec [e,@cacheStore,@cacheFlush]

end Rank2.Online.Batch
