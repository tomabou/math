import Rank2.OnlineStrips.Prune

/-! Real pivot slots in a group, in strictly increasing column order.
No stream lookup traverses a linked list. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

namespace Ticket
variable (x : Layout Y) (j : Ref Y)
    (k : Columns e) (w : Header (s.panels j.idx) c b)

@[macro_inline] def choose (i : I) : Option (RealSlot (s.panels j.idx).labels) :=
  if ho : zone x.physical j.root (k.value i).1 = true then
    let z : Slots (Y.forest.set j.idx) e := ⟨i, by
      rw [k.correct,zone,j.part x.valid] at ho;exact ho⟩
    if hf : (w.value z).isLeft = true then
      some ⟨z,by rwa [← w.correct]⟩
    else none
  else none

theorem choose_ok (i : I) (z : RealSlot (s.panels j.idx).labels) :
    choose x j k w i = some z ↔ z.val.val = i := by
  unfold choose
  split
  · dsimp only
    split
    · simp [Subtype.ext_iff,eq_comm]
    · next hf =>
      simp only [reduceCtorEq,false_iff]
      intro he
      apply hf
      rw [w.correct]
      have hu : (⟨i,by rw [← he];exact z.val.property⟩ :
          Slots (Y.forest.set j.idx) e) = z.val := Subtype.ext he.symm
      rw [hu]
      exact z.property
  · next ho =>
    simp only [reduceCtorEq,false_iff]
    intro he
    apply ho
    rw [k.correct,zone,j.part x.valid,← he]
    exact z.val.property

@[macro_inline] def value (z : RealSlot (s.panels j.idx).labels) :=
  (w.value z.val).getLeft (by rw [w.correct];exact z.property)

theorem correct (z : RealSlot (s.panels j.idx).labels) :
    value j w z = pos (s.panels j.idx).labels z := by
  simp only [value,pos,w.correct]

@[macro_inline] def make : Run (OnlineCache.Stamp s j) :=
  let f := choose x j k w
  let q := Prune.prune k.slots f
  .step ⟨q.val,Prune.sorted (f:=f) k.order (fun z => z.val.val) (choose_ok x j k w),
    value j w,correct j w⟩ (q.work+24)

theorem price :
    (make x j k w).work ≤ 128*(Fintype.card I+1) ∧ (make x j k w).peak = 0 := by
  have h := (Prune.fee k.slots (choose x j k w)).1
  rw [k.order.card] at h
  refine ⟨?_,rfl⟩
  simp only [make,Run.step]
  omega
end Ticket
end Rank2.OnlineStrips
