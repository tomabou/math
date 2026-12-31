import Rank2.OnlineCache.Logical
import Rank2.OnlineCache.Book

/-! The simulation of the prefix materializes streams of addresses and the
ambient blank row. The physical prefix does more: it obtains the masks
and the three deduplicated lists in the same asymptotic budget. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

variable [Fintype I] [Fintype J] [Fintype T]

variable [Address I] [Address T] [Address J] [Listing I] [Listing T] [Listing J]
  [Numbered J] [DecidableEq J] {f g : I → J} {r s : T → J} {e u : Finset J} {q : Code A B}

omit [DecidableEq J] in
theorem cost {N : ℕ} (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee T ≤ 64) (hc : 256 ≤ c) :
    Credit N c 256 (meter I T J) (setup f g r s).work := by
  have hn : Fintype.card I+Fintype.card T+Fintype.card J ≤ meter I T J := by
    unfold meter; omega
  refine ((setup_work hi hj ht).trans (listCost_rate (N:=N+meter I T J) (by omega))).trans ?_
  apply Nat.mul_le_mul_right
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_le_mul hc hn) _

@[macro_inline] def dispatch (f g : I → J) (r s : T → J)
    (he : Maps f g e) (hu : Maps r s u) (hi : Listing.fee I ≤ 64)
    (hj : Listing.fee J ≤ 32) (ht : Listing.fee T ≤ 64)
    (v : ∀ x, Good x e u → EC q c b) (hc : 256 ≤ c) :
    EC (prefetch f g r s q) c (256+b+1) where
  run h x :=
    let p := setup f g r s
    let a := (v p.val (setup_ok he hu)).run h x
    ⟨a.val,p.work+a.work+16,a.peak⟩
  ok := by
    intro K _ _ N h x y hx
    rw [prefetch_eq]
    have hv := (v _ (setup_ok he hu)).ok h hx
    exact ⟨hv.rep.mono (by dsimp;omega), hv.peak,
      (cost hi hj ht hc).join hv.paid (by omega)⟩
  same := by
    intro K _ _ h j x
    have hv := (v _ (setup_ok he hu)).same h j x
    exact ⟨hv.1,congrArg (fun a => (setup f g r s).work+a+16) hv.2⟩

end Rank2.OnlineCache
