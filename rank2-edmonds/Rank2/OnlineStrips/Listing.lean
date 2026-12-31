import Rank2.OnlineStrips.Row

/-! Produce the sorted global list of hit sites by concatenating
rows. Each row traverses its precomputed list once. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open Address
variable {l : Stands A Y e}

abbrev Rows (l : Stands A Y e) := ∀ i : Line m, Row l i

namespace Rows
variable (v : Rows l)

@[macro_inline] def emit (i : Line m) :=
  (v i).keys.items.map (fun j => (⟨(i,j.val),j.property⟩ : Subtype (Hit l)))

theorem emits (i : Line m) (z : Subtype (Hit l)) :
    z ∈ emit v i ↔ z.val.1 = i := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl
  rcases z with ⟨⟨u,j⟩,hw⟩
  rintro (rfl : u=i)
  exact List.mem_map.mpr ⟨⟨j,hw⟩,(v u).keys.full _,rfl⟩

theorem emit_sorted (i : Line m) : Sorted (emit v i) := by
  rw [emit,Sorted,List.pairwise_map]
  exact List.Pairwise.imp (fun h => Nat.add_lt_add_left h _) (v i).keys.order

@[macro_inline] def sweep (w : List (Line m)) : Run (List (Subtype (Hit l))) :=
  w.foldr (fun i u =>
    let l := emit v i
    Run.step (l ++ u.val) (u.work + 32*l.length+128)) (.step [] 8)

theorem sweep_spec (w : List (Line m)) :
    (sweep v w).val = w.flatMap (emit v) ∧
    (sweep v w).work ≤ w.length*(64*Fintype.card I+128)+8 := by
  induction w with
  | nil => exact ⟨rfl,by simp [sweep,Run.step]⟩
  | cons i w ih =>
    have hi : (emit v i).length ≤ 2*Fintype.card I := by
      rw [emit,List.length_map];exact (v i).size
    constructor
    · exact congrArg ((emit v i) ++ ·) ih.1
    change (sweep v w).work+32*(emit v i).length+128 ≤ _
    rw [List.length_cons,Nat.succ_mul w.length]
    omega

theorem sweep_sorted (w : List (Line m)) (h : Sorted w) :
    Sorted (sweep v w).val := by
  rw [(sweep_spec v w).1]
  induction w with
  | nil => exact .nil
  | cons i w ih =>
    obtain ⟨hi,hw⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨emit_sorted v i,ih hw,?_⟩
    intro a ha z hz
    obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
    have he : key a.val.1 < key z.val.1 := by
      rw [(emits v i a).mp ha,(emits v j z).mp hz]
      exact hi _ hj
    exact mul_mono he a.val.2 z.val.2

@[macro_inline] def list : Run (Range (Subtype (Hit l))) :=
  let q := Listing.make (I:=Line m) ()
  let t := sweep v q.val
  have ht : ∀ z, z ∈ t.val := fun z => by
    rw [(sweep_spec v q.val).1]
    exact List.mem_flatMap.mpr ⟨z.val.1,Listing.all _,(emits v _ z).mpr rfl⟩
  .step ⟨t.val,sweep_sorted v q.val Listing.sorted,ht⟩ (q.work+t.work+32)

theorem list_fee :
    (list v).work ≤ 4096*limit (2*m)*(m+1)*(Fintype.card I+1) ∧ (list v).peak=0 := by
  refine ⟨?_,rfl⟩
  have hs := (sweep_spec v (Listing.make (I:=Line m) ()).val).2
  have hl := Listing.work (I:=Line m)
  have hc : Fintype.card (Line m) = 2*m := by simp [Line,mul_comm]
  rw [Listing.length,hc] at hs
  rw [Listing.length,hc,listCost,show Listing.fee (Line m) = 3 from rfl] at hl
  have hh : 1 ≤ limit (2*m) := by unfold limit;omega
  simp only [list,Run.step]
  nlinarith [Nat.mul_le_mul_right ((2*m+1)*(Fintype.card I+1)) hh,
    Nat.zero_le (m*Fintype.card I)]
end Rows
end Rank2.OnlineStrips
