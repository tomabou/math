import Rank2.OnlineCache.Prefetch
import Rank2.OnlineCache.Serve

/-! Reads of retained or new cache entries through the prepared
old-column mask. All table generations use ordered listings. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

variable [Fintype I] [DecidableEq J] {e f : Finset J} [Numbered J]

@[macro_inline] def issueEC (I : Type) [Fintype I] (e f : Finset J) (v : Bits J)
    (hv : ∀ j, v.read j = true ↔ j ∈ e) (i : I) (j : f) (hc : 16 ≤ c) :
    EC (issue I e f i j) c 0 := by
  if h : v.read j.val then
    rw [issue,dite_eq_left ((hv _).mp h)]
    exact ((EC.fst (A:=Mat I e) (B:=Mat I ↥(f \ e : Finset J))).atIdx i (by omega)).read
      (EC.addr (⟨j.val,(hv _).mp h⟩ : e) (by omega)) (by omega)
  else
    have he := mt (hv _).mpr h
    rw [issue,dite_eq_right he]
    exact ((EC.snd (A:=Mat I e) (B:=Mat I ↥(f \ e : Finset J))).atIdx i (by omega)).read
      (EC.addr (⟨j.val,Finset.mem_sdiff.mpr ⟨j.property,he⟩⟩ : ↥(f \ e : Finset J))
        (by omega)) (by omega)

variable [Address I] [Listing I] [Address J]

@[noinline,nospecialize] def uniteEC (I : Type) [Fintype I] [Address I] [Listing I]
    (e f : Finset J) (v : Bits J) (hv : ∀ j, v.read j = true ↔ j ∈ e)
    (hi : Listing.fee I ≤ 32) (hc : 64 ≤ c) :
    EC (unite I e f) c 33 := by
  refine EC.mono (c:=c) (a:=Listing.fee I+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=2) (fun i => ?_) (by omega)
  exact EC.tab (a:=0) (fun j => issueEC I e f v hv i j (by omega))
    (show 0+1+1 ≤ c by omega)

end Rank2.OnlineCache
