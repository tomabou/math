import Rank2.OnlineFrame.Position

/-! Rank and select under sparse keys. Keys which do not occur
are never queried by a properly typed computation. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Online Address UniformForest
variable {I : Type} [Address I]

structure Packed (I : Type) [Address I] where
  n : ℕ
  data : Vector I n
  addr : Vector ℕ (span I)
  at_slot : ∀ i : Fin n, addr.get (idx (data.get i)) = i.val
  full : ∀ i : I, i ∈ data.toList
  order : Sorted data.toList

namespace Packed

theorem exists_at (v : Packed I) (i : I) : ∃ j : Fin v.n, v.data.get j = i := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (v.full i)
  have ht : j < v.n := by simpa using hj
  exact ⟨⟨j,ht⟩,by simpa [Vector.get] using h⟩

theorem pos_lt (v : Packed I) (i : I) : v.addr.get (idx i) < v.n := by
  obtain ⟨j,rfl⟩ := v.exists_at i
  exact (v.at_slot j).trans_lt j.isLt

@[instance_reducible] def number (v : Packed I) : Numbered I where
  size := v.n
  code :=
    { toFun := fun i => ⟨v.addr.get (idx i),v.pos_lt i⟩
      invFun := v.data.get
      right_inv := fun i => Fin.ext (v.at_slot i)
      left_inv := by
        intro i
        obtain ⟨j,rfl⟩ := v.exists_at i
        exact congrArg v.data.get (Fin.ext (v.at_slot j)) }

theorem ranked (v : Packed I) : @Ranked I v.number _ := by
  let _ := v.number
  constructor
  intro i j h
  let a := Numbered.code i
  let b := Numbered.code j
  have ht := List.pairwise_iff_getElem.mp v.order a.val b.val
    (by rw [Vector.length_toList];exact a.isLt) (by rw [Vector.length_toList];exact b.isLt) h
  change key _ < key _ at ht
  have ai : v.data.get a = i := Numbered.code.symm_apply_apply i
  have bj : v.data.get b = j := Numbered.code.symm_apply_apply j
  change key (v.data.get a) < key (v.data.get b) at ht
  rwa [ai,bj] at ht
end Packed

def pack (l : List I) (hs : Sorted l) (hf : ∀ i, i ∈ l) :
    Run (Packed I) :=
  let d := storeList l.length l rfl
  let a := record (Vector.replicate (span I) 0) 0 l
  let z : Packed I :=
    { n := l.length
      data := d.val
      addr := a.val
      at_slot := by
        intro i
        have h : d.val.toList = l := (storeList_ok _ _ rfl).val
        have he : d.val.get i = l[i.val] := by
          simpa [Vector.get] using
            (List.getElem_of_eq h (i:=i.val) (by rw [h];exact i.isLt))
        rw [he]
        exact (record_at _ _ _ hs.nodup _ _).trans (Nat.zero_add _)
      full := fun i => ((storeList_ok _ _ rfl).val.symm ▸ hf i)
      order := by rw [show d.val.toList = _ from (storeList_ok _ _ rfl).val];exact hs }
  .step z (span I+l.length+d.work+a.work+32)

theorem pack_ok (l : List I) (hs : Sorted l) (hf : ∀ i, i ∈ l) :
    (pack l hs hf).work ≤ span I + 48*l.length+64 ∧
    (pack l hs hf).peak = 0 ∧ (pack l hs hf).val.n = l.length := by
  have hd := (storeList_ok l.length l rfl).work
  have ha := (record_ok (I:=I) (Vector.replicate (span I) 0) 0 l).1
  exact ⟨by simp only [pack,Run.step]; omega,rfl,rfl⟩

end Rank2.OnlineFrame
