import Rank2.OnlineBatch.Decks
import Rank2.Large.Upload

/-! Stream all group labels without first computing a union. Each group
is fetched once per requested label and contributes two coordinates per
member, including when several groups coincide. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m : ℕ}

abbrev pairs (l : List (Fin m)) : List (Line m) :=
  l.flatMap fun i => (List.finRange 2).map (Prod.mk i)

@[simp] theorem pairs_length (l : List (Fin m)) : (pairs l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      List.length_cons,Nat.mul_succ] at ih ⊢
    omega

def prependPairs : List (Fin m) → List (Line m) → Run (List (Line m))
  | [],r => .step r 8
  | i::l,r =>
    let t := prependPairs l r
    ⟨(i,0)::(i,1)::t.val,t.work+24,t.peak⟩

theorem prependPairs_eq (l : List (Fin m)) (r : List (Line m)) :
    prependPairs l r = .step (pairs l ++ r) (24*l.length+8) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [prependPairs,ih,List.length_cons,Nat.mul_succ]
    rfl

def streamRun (p : Districts (Fin m)) : List (Fin m) → Run (List (Line m))
  | [] => .step [] 8
  | i::l =>
    let u := p.group.read i
    let v := orderedRun u.val
    let r := streamRun p l
    let s := prependPairs v.val r.val
    ⟨s.val,u.work+v.work+r.work+s.work+48,max u.peak (max v.peak (max r.peak s.peak))⟩

theorem stream_value (p : Districts (Fin m)) (l : List (Fin m)) :
    (streamRun p l).val = Site.stream p.logical l ∧ (streamRun p l).peak = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [streamRun,prependPairs_eq,p.group.peak,(orderedRun_ok _).2.2,ih.2,
      Nat.max_zero,Run.step,(orderedRun_ok _).1,ih.1]
    exact ⟨rfl,trivial⟩

theorem stream_cost (p : Districts (Fin m)) (l : List (Fin m)) :
    (streamRun p l).work ≤ 20000*limit m*(l.length+(Site.stream p.logical l).length)+8 := by
  induction l with
  | nil => simp only [streamRun,Run.step,Site.stream,List.flatMap_nil,
      List.length_nil,Nat.zero_add,Nat.mul_zero,le_refl]
  | cons i l ih =>
    let G := (p.group.read i).val
    have ht : Site.stream p.logical (i::l) = pairs (ordered G) ++ Site.stream p.logical l := rfl
    have h := p.group.work i
    rw [Fintype.card_fin] at h
    have hf := (orderedRun_ok G).2.1
    have hg : G.card ≤ m := by simpa using G.card_le_univ
    have hu := Nat.mul_le_mul_right G.card (Nat.mul_le_mul_left 256 (limit_mono hg))
    have hm : 2 ≤ limit m := by unfold limit;omega
    have hy := Nat.mul_le_mul_right G.card hm
    have he : 20000*limit m*((i::l).length+(Site.stream p.logical (i::l)).length) =
        20000*limit m*(l.length+(Site.stream p.logical l).length)+20000*limit m+
          40000*(limit m*G.card) := by
      rw [ht,List.length_append,pairs_length,length_ordered,List.length_cons]
      ring
    rw [streamRun,prependPairs_eq,(orderedRun_ok _).1,he]
    dsimp only [Run.step]
    simp only [G,length_ordered,Nat.mul_assoc 256] at *
    omega

end Rank2.Online.Batch
