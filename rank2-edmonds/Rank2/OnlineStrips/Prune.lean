import Rank2.OnlineStrips.Host
import Rank2.OnlineCache.Cover
import Rank2.UniformForest.Stack

/-! Compact an ordered pivot stream. The one-row test only reads
a saved label and one partition header. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

namespace Prune

def gather (f : I → Option J) : List I → Run (List J)
  | [] => .step [] 8
  | i::l =>
    let t := gather f l
    match f i with
    | some j => .step (j::t.val) (t.work+64)
    | none => .step t.val (t.work+64)

theorem gather_ok (f : I → Option J) (l : List I) :
    (gather f l).val = l.filterMap f ∧
    (gather f l).work = l.length*64+8 ∧ (gather f l).peak = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i l ih =>
    cases he : f i <;>
      simp [gather,Run.step,he,ih.1,ih.2.1,Nat.add_mul]

def vectorize (l : List J) : Run (Queue.Stream J) :=
  let n := l.length
  let a := storeList n l rfl
  .step ⟨n,a.val.get⟩ (n*8+a.work+16)

theorem vectorize_ok (l : List J) :
    (vectorize l).val.items = l ∧
    (vectorize l).work ≤ l.length*18+26 := by
  have hs := storeList_ok l.length l rfl
  constructor
  · change List.ofFn (storeList l.length l rfl).val.get = l
    change (List.ofFn fun i : Fin l.length => (storeList l.length l rfl).val[i.val]) = l
    rw [← Vector.toList_ofFn,Vector.ofFn_getElem]
    exact hs.val
  change l.length*8+(storeList l.length l rfl).work+16 ≤ _
  have := hs.work
  omega

def prune (s : Queue.Stream I) (f : I → Option J) : Run (Queue.Stream J) :=
  let a := gather f s.items
  let t := vectorize a.val
  .step t.val (16*s.size+a.work+t.work+32)

theorem fee (s : Queue.Stream I) (f : I → Option J) :
    (prune s f).work ≤ 100*(s.size+1) ∧ (prune s f).peak = 0 := by
  refine ⟨?_, rfl⟩
  have ha := gather_ok f s.items
  have ht := (vectorize_ok (gather f s.items).val).2
  rw [ha.1] at ht
  have hu := List.length_filterMap_le f s.items
  have hd : s.items.length = s.size := List.length_ofFn
  simp only [prune,Run.step,ha.1,ha.2.1]
  omega

theorem items (s : Queue.Stream I) (f : I → Option J) :
    (prune s f).val.items = s.items.filterMap f :=
  (vectorize_ok _).1.trans (gather_ok f s.items).1

theorem pairwise {s : Queue.Stream I} {k : I → ℕ} (hs : s.Sorted k) :
    s.items.Pairwise (fun i j => k i < k j) := by
  rw [Queue.Stream.items,List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact hs.strict (show (⟨i,_⟩ : Fin s.size) < ⟨j,_⟩ from hij)

theorem sorted {s : Queue.Stream I} {k : I → ℕ} {f : I → Option J}
    (hs : s.Sorted k) (u : J → I) (hf : ∀ i j, f i = some j ↔ u j = i) :
    (prune s f).val.Sorted (k ∘ u) := by
  constructor
  · have hw : (prune s f).val.items.Pairwise (fun i j => k (u i) < k (u j)) := by
      rw [items]
      exact (pairwise hs).filterMap f fun _ _ h _ hi _ hj => by
        rw [(hf _ _).mp hi,(hf _ _).mp hj]
        exact h
    rw [Queue.Stream.items,List.pairwise_iff_getElem] at hw
    intro i j hij
    have hv := hw i.val j.val (by simp) (by simp) hij
    rw [List.getElem_ofFn,List.getElem_ofFn] at hv
    exact hv
  intro j
  rw [← List.mem_ofFn]
  change j ∈ (prune s f).val.items
  rw [items,List.mem_filterMap]
  exact ⟨_, List.mem_ofFn.mpr (hs.onto (u j)),(hf _ _).mpr rfl⟩
end Prune
end Rank2.OnlineStrips
