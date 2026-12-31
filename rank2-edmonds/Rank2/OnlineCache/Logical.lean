import Rank2.Forest.CacheSplice
import Rank2.OnlineDelay.Contract

/-! The source prefix materializes streams of addresses and the
ambient blank row. The physical prefix does more: it obtains the masks
and the three deduplicated lists in the same asymptotic budget. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

variable [Fintype I] [Fintype J] [Fintype T]

def queue (A : Wire) (f g : I → J) : Code A (Table I (Both (Addr J) (Addr J))) :=
  .tab fun i => .pair (.addr (f i)) (.addr (g i))

def prefetch (f g : I → J) (r s : T → J) (q : Code A B) : Code A B :=
  .keep (.pair (queue A f g) (.pair (queue A r s) (.tab fun _ : J => .flag false)))
    (.seq .fst q)

def meter (I T J : Type) [Fintype I] [Fintype T] [Fintype J] :=
  4*Fintype.card I+4*Fintype.card T+3*Fintype.card J

theorem prefetch_eq (f g : I → J) (r s : T → J) (q : Code A B)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : A K) :
    (prefetch f g r s q).run h x =
      ⟨(q.run h x).val,meter I T J+(q.run h x).work,(q.run h x).peak⟩ := by
  simp [prefetch,Code.run,queue,Run.tab,Run.step,Run.pure,Run.bind,meter,Nat.mul_comm,
    Nat.add_assoc]

theorem meter_small (hi : Fintype.card I ≤ w) (ht : Fintype.card T ≤ w)
    (hj : Fintype.card J ≤ w) : meter I T J ≤ 35*w := by
  unfold meter
  omega

end Rank2.OnlineCache
