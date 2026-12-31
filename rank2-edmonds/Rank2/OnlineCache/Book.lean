import Rank2.OnlineCache.Masks

/-! The two input streams are independent of the field. The cache
directory stores sorted, duplicate-free lists and a direct old-column
presence mask. Constructing all three lists is explicitly charged. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Numbered
variable [Numbered J]

structure Book (J : Type) [Numbered J] where
  kept : Finset J
  next : Finset J
  more : Finset J
  mask : Bits J

structure Good (x : Book J) (e f : Finset J) [DecidableEq J] : Prop where
  old : x.kept = e
  new : x.next = f
  missing : x.more = f \ e
  bits : ∀ j, x.mask.read j = true ↔ j ∈ x.kept

variable [Address I] [Listing I] [Address J] [Listing J] [Address T] [Listing T]

def setup (f g : I → J) (r s : T → J) : Run (Book J) :=
  let x := dual f g
  let y := dual r s
  let a := freshSet (fun j => x.val.read j)
  let b := freshSet (fun j => y.val.read j)
  let z := freshSet (fun j => y.val.read j && ! x.val.read j)
  .step ⟨a.val,b.val,z.val,x.val⟩ (x.work+y.work+a.work+b.work+z.work+32)

variable {f g : I → J} {r s : T → J} {e u : Finset J}

theorem setup_ok [DecidableEq J] (he : Maps f g e) (hu : Maps r s u) :
    Good (setup f g r s).val e u := by
  constructor
  · ext j
    exact (freshSet_mem _ _).trans (dual_bits he _)
  · ext j
    exact (freshSet_mem _ _).trans (dual_bits hu _)
  · ext j
    simp only [setup,Run.step,freshSet_mem,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,dual_bits he,dual_bits hu,Finset.mem_sdiff]
  intro j
  exact (freshSet_mem _ _).symm

variable [Fintype I] [Fintype J] [Fintype T]

omit [Numbered J] [Address J] [Listing J] [Fintype J] in
theorem listed {v : ℕ} (h : Listing.fee I ≤ v) (hn : Fintype.card I ≤ n) :
    (Listing.make (I:=I) ()).work ≤ listCost v n :=
  (Listing.work (I:=I)).trans (listCost_mono h (by rwa [Listing.length]))

theorem setup_work (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee T ≤ 64) :
    (setup f g r s).work ≤ listCost 256 (Fintype.card I+Fintype.card T+Fintype.card J) := by
  let n := Fintype.card I+Fintype.card T+Fintype.card J
  have ha := listed hi (show Fintype.card I ≤ n by unfold n;omega)
  have hb := listed ht (show Fintype.card T ≤ n by unfold n;omega)
  have hc := listed hj (show Fintype.card J ≤ n by unfold n;omega)
  have hd := Nat.mul_le_mul_right (n+1) (show 1 ≤ limit n by unfold limit;omega)
  simp only [setup,dual,freshSet,Run.step,(trace_ok _ _ _ _).1,Listing.length,
    size_card,listCost,Nat.mul_assoc] at *
  unfold n at *
  omega

end Rank2.OnlineCache
