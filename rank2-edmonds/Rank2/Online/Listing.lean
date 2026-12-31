import Rank2.Online.Store

/-! Finite index sets with executable enumeration. An empty guard lets
us skip an arbitrarily large factor of an empty Cartesian product. A fee
depends on the constructor depth of the index type, not its cardinality. -/
set_option autoImplicit false
namespace Rank2.Online

def listCost (fee n : ℕ) := fee * (512 * limit n * (n+1))

class Listing (I : Type) [Address I] where
  fee : ℕ
  empty : Bool
  make : Unit → Run (List I)
  test : empty = true ↔ (make ()).val = []
  sorted : Sorted (make ()).val
  all : ∀ i, i ∈ (make ()).val
  work : (make ()).work ≤ listCost fee (make ()).val.length
  peak : (make ()).peak = 0

namespace Listing
variable {I A : Type} [Address I] [Listing I]

def collect (f : I → Run A) : Run (Store I A) :=
  let l := make (I:=I) ()
  let t := Store.build l.val (sorted (I:=I)) all f
  ⟨t.val,l.work+t.work+16,t.peak⟩

theorem read (f : I → Run A) (i : I) : ((collect f).val.read i).val = (f i).val :=
  Store.read_build _ (sorted (I:=I)) all f i

theorem same {f g : I → Run A} (h : ∀ i, Same (f i) (g i)) :
    Same (collect f) (collect g) :=
  let hs := Store.same_build _ (sorted (I:=I)) all h
  ⟨hs.1,congrArg (fun x => (make (I:=I) ()).work+x+16) hs.2⟩

variable [Fintype I]

theorem complete [DecidableEq I] : (make (I:=I) ()).val.toFinset = Finset.univ := by
  ext i
  simp [all i]

theorem order : (make (I:=I) ()).val = ordered Finset.univ := by
  classical
  have h : Sorted (make (I:=I) ()).val := sorted
  have hp := h.nodup
  have hq := nodup_ordered (Finset.univ : Finset I)
  have pe : (make (I:=I) ()).val.Perm (ordered Finset.univ) :=
    List.perm_ext_iff_of_nodup hp hq |>.mpr (by simp [all])
  apply List.Perm.eq_of_pairwise' (r:=Address.before) _ _ pe
  · exact List.Pairwise.imp (fun z => le_of_lt z) h
  exact List.Pairwise.imp (fun z => le_of_lt z) (pairwise_ordered _)

theorem length : (make (I:=I) ()).val.length = Fintype.card I := by
  rw [order,length_ordered,Finset.card_univ]

theorem depth (f : I → Run A) : (collect f).val.tree.depth ≤ limit (Fintype.card I) := by
  rw [← length]
  exact Store.depth_build _ (sorted (I:=I)) all f

theorem collect_peak (f : I → Run A) :
    (collect f).peak = Finset.univ.sup (fun i => (f i).peak) := by
  change (Store.build _ (sorted (I:=I)) all f).peak = _
  rw [Store.peak_build]
  apply le_antisymm
  · exact leafPeak_le.mpr fun i _ => Finset.le_sup (f:=fun i => (f i).peak) (Finset.mem_univ i)
  exact Finset.sup_le fun i _ => leafPeak_le.mp le_rfl i (all i)

theorem collect_work (f : I → Run A) :
    (collect f).work ≤ (∑ i, (f i).work) + listCost (fee I+1) (Fintype.card I) := by
  classical
  have hl := work (I:=I)
  have ht := Store.work_build _ (sorted (I:=I)) all f
  have hs : leafWork f (make (I:=I) ()).val = ∑ i, (f i).work := by
    rw [leafWork,← List.sum_toFinset _ (sorted (I:=I)).nodup,complete]
  rw [hs] at ht
  rw [← length]
  simp only [collect,listCost] at *
  rw [Nat.succ_mul]
  rw [Nat.mul_succ (512*_)] at hl ⊢
  have hm : 1 ≤ limit (make (I:=I) ()).val.length := by unfold limit;omega
  rw [Nat.mul_assoc 256] at ht
  rw [Nat.mul_assoc 512] at *
  omega

end Listing
end Rank2.Online
