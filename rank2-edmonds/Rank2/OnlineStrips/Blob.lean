import Rank2.OnlineStrips.Ticket
import Rank2.OnlineStrips.Marks

/-! A root directory contains its sorted pivot stream, a direct column
membership test, and the sorted list of requested positions. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open OnlineCache (Stamp)

structure Blob (s : Curtain Y e) (j : Ref Y) where
  stamp : Stamp s j
  flag : Line m → Bool
  exact : ∀ q, flag q = true ↔ q ∈ requested s.panels (some j.idx)
  keys : Range ↥(requested s.panels (some j.idx))

namespace Blob
variable (x : Layout Y) (j : Ref Y) (st : Stamp s j)

theorem vacant (h : st.order.size = 0) (q : Line m) :
    q ∉ requested s.panels (some j.idx) := by
  have he : ∀ i : RealSlot (s.panels j.idx).labels, False := by
    intro i
    obtain ⟨a,_⟩ := st.sorted.onto i
    have := a.isLt
    omega
  have hd : columns (s.panels j.idx).labels = ∅ := by
    ext i
    rw [columns,Finset.mem_image]
    simp only [Finset.notMem_empty,iff_false]
    rintro ⟨z,_⟩
    exact he z
  change q ∉ Meso.Cache.needs Y (columns (s.panels j.idx).labels)
  simp [hd,Meso.Cache.needs]

@[macro_inline] def empty (h : st.order.size = 0) : Blob s j where
  stamp := st
  flag _ := false
  exact q := iff_of_false Bool.false_ne_true (vacant j st h q)
  keys := ⟨[],.nil,fun i => (vacant j st h i.val i.property).elim⟩

@[macro_inline] def load : Run (Blob s j) :=
  if h : st.order.size = 0 then .step (empty j st h) 32 else
    let t := Picks.bits x j st
    let f := Picks.bit t.val
    let u := filterRange (fun i => f i = true)
    have hv : (fun i => f i = true) = (fun i => i ∈ requested s.panels (some j.idx)) :=
      funext fun i => propext (Picks.bits_ok x j st i)
    .step ⟨st,f,Picks.bits_ok x j st,Eq.mp
      (congrArg (fun D => Range (Subtype D)) hv) u.val⟩ (t.work+u.work+32)

def unitFee (m : ℕ) := 8192*limit (2*m)*(m+1)

theorem charge :
    (load x j st).work ≤ 32+unitFee m*Fintype.card (Slots (Y.forest.set j.idx) e) ∧
    (load x j st).peak = 0 := by
  have ht := Picks.bits_fee x j st
  have hu := (filter_work (fun i => Picks.bit (Picks.bits x j st).val i = true)).1
  have hl : Listing.fee (Line m) = 3 := rfl
  have hc : Fintype.card (Line m) = 2*m := by simp [Line,mul_comm]
  rw [listCost,hl,hc] at hu
  have hs : st.order.size ≤ Fintype.card (Slots (Y.forest.set j.idx) e) :=
    st.sorted.card.le.trans (count_le _)
  unfold load
  split
  · exact ⟨Nat.le_add_right ..,rfl⟩
  · next h =>
    have hm : 1 ≤ limit (2*m) := by unfold limit;omega
    have hn := Nat.mul_le_mul_right (m+1) hm
    have hp : 1 ≤ st.order.size := by omega
    have hk := Nat.mul_le_mul_left (unitFee m) hs
    refine ⟨le_trans ?_ (Nat.add_le_add_left hk 32),rfl⟩
    simp only [Run.step]
    unfold unitFee
    have hr : 80 ≤ 8192*limit (2*m)*(m+1) := by nlinarith
    nlinarith [Nat.mul_le_mul hr (Nat.zero_le (st.order.size-1)),
      show st.order.size-1+1 = st.order.size by omega]
end Blob
end Rank2.OnlineStrips
