import Rank2.OnlineMatrix.Split
import Rank2.Auto.Emit

/-! A total program is specified at all dimensions. The validity
theorem only needs the branch in which the long side fits. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open Numbered UniformMM
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Numbered I]
    [Address I] [Address J] [Address S]
    (B : Config) (n u : ℕ)

def stripes (n u : ℕ) := u/n+1

noncomputable def vertical (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
    [Numbered I] [Address J] [Address S] : MM.Product I J S :=
  if h : size I ≤ stripes n u*n then
    tall (product B n (Fin n) J S) h
  else Code.matrix fun _ _ => .lit false

noncomputable def horizontal (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
    [Numbered I] [Address J] [Address S] : MM.Product J I S :=
  MM.swap (vertical B n u I J S)

variable [Listing I] [Listing J] [Listing S] {c : ℕ}

set_option maxHeartbeats 600000 in
@[macro_inline] def tallRun (hc : 64+Listing.fee I+Listing.fee J+Listing.fee S ≤ c) :
    EC (vertical B n u I J S) c (24+Listing.fee I+Listing.fee S) := by
  emit_ec [@mul]

set_option maxHeartbeats 600000 in
@[macro_inline] def wideRun (hc : 64+Listing.fee I+Listing.fee J+Listing.fee S ≤ c) :
    EC (horizontal B n u I J S) c
      (48+2*Listing.fee I+Listing.fee J+2*Listing.fee S) := by
  emit_ec [@tallRun]

end Rank2.Online.Ordinal

