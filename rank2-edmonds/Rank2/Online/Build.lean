import Rank2.Online.Split

/-! Top-down construction of a balanced dictionary in sorted key order.
The user-supplied computation is called exactly once at each leaf. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I A : Type} {f : I → Run A}

def leafWork (f : I → Run A) (l : List I) := (l.map fun i => (f i).work).sum

def leafPeak (f : I → Run A) : List I → ℕ
  | [] => 0
  | i::l => max (f i).peak (leafPeak f l)

theorem leafWork_append (f : I → Run A) (l r : List I) :
    leafWork f (l++r) = leafWork f l + leafWork f r := by
  simp only [leafWork,List.map_append,List.sum_append]

theorem leafPeak_append (f : I → Run A) (l r : List I) :
    leafPeak f (l++r) = max (leafPeak f l) (leafPeak f r) := by
  induction l with
  | nil => simp [leafPeak]
  | cons i l ih => simp only [List.cons_append,leafPeak,ih,max_assoc]

theorem leafPeak_le {l : List I} {t : ℕ} :
    leafPeak f l ≤ t ↔ ∀ i ∈ l, (f i).peak ≤ t := by
  induction l with
  | nil => simp [leafPeak]
  | cons i l ih => simp [leafPeak,ih]

variable [Address I]

def Sorted (l : List I) := l.Pairwise fun x y => key x < key y

theorem Sorted.nodup {l : List I} (h : Sorted l) : l.Nodup :=
  List.Pairwise.imp (fun h => mt (congrArg key) (Nat.ne_of_lt h)) h

theorem Sorted.split {l r : List I} (h : Sorted (l++r)) (hr : r ≠ []) (i : I) :
    Sorted l ∧ Sorted r ∧
      (∀ j ∈ l, key j < key (r.headD i)) ∧
      (∀ j ∈ r, key (r.headD i) ≤ key j) := by
  obtain ⟨hs,ht,hu⟩ := List.pairwise_append.mp h
  cases r with
  | nil => contradiction
  | cons y ys =>
    refine ⟨hs,ht,fun j hj => hu _ hj y (by simp),fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_rfl
    exact ((List.pairwise_cons.mp ht).1 _ hj).le

def buildTree (f : I → Run A) : ℕ → List I → Run (Tree A)
  | 0, _ => .step .nil 4
  | _+1, [] => .step .nil 8
  | _+1, [i] =>
    let u := f i
    ⟨.leaf (key i) u.val,16+u.work,u.peak⟩
  | d+1, i::j::xs =>
    let s := bisect (i::j::xs) (i::j::xs)
    let pivot := key (s.val.2.headD i)
    let u := buildTree f d s.val.1
    let v := buildTree f d s.val.2
    ⟨.fork pivot u.val v.val,24+s.work+u.work+v.work,max u.peak v.peak⟩

structure Built (f : I → Run A) (h : ℕ) (l : List I) (t : Run (Tree A)) : Prop where
  read : ∀ i ∈ l, (t.val.read (key i)).val = some (f i).val
  depth : t.val.depth ≤ h+1
  work : t.work ≤ allot h l.length + leafWork f l
  peak : t.peak = leafPeak f l

theorem buildTree_ok (f : I → Run A) (d h : ℕ) (l : List I)
    (hd : l.length < d) (hh : l.length ≤ 2^h) (hs : Sorted l) :
    Built f h l (buildTree f d l) := by
  induction d generalizing h l with
  | zero => omega
  | succ d ih =>
    match l with
    | [] =>
      refine ⟨by simp,Nat.zero_le _,?_,rfl⟩
      simp [buildTree,Run.step,allot]
    | [i] =>
      refine ⟨?_,Nat.succ_le_succ (Nat.zero_le _),?_,?_⟩
      · simp [buildTree,Tree.read,Run.step]
      · simp only [buildTree,allot,leafWork,List.length_cons,List.length_nil,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · simp [buildTree,leafPeak]
    | i::j::xs =>
      have hn : 2 ≤ (i::j::xs).length := by simp
      cases h with
      | zero => rw [Nat.pow_zero] at hh;omega
      | succ h =>
        obtain ⟨e,hd₁,hd₂,hh₁,hh₂,hr,hw,_⟩ := split_bounds (i::j::xs) hd hn hh
        obtain ⟨hs₁,hs₂,hleft,hright⟩ := Sorted.split (e.symm ▸ hs) hr i
        have hl := ih h _ hd₁ hh₁ hs₁
        have ht := ih h _ hd₂ hh₂ hs₂
        rw [buildTree]
        refine ⟨?_,Nat.succ_le_succ (max_le hl.depth ht.depth),?_,?_⟩
        · intro k hk
          rw [← e,List.mem_append] at hk
          simp only [Tree.read]
          rcases hk with hk|hk
          · simp only [hleft _ hk,↓reduceIte]
            exact hl.read _ hk
          simp only [not_lt.mpr (hright _ hk),↓reduceIte]
          exact ht.read _ hk
        · have h₁ := hl.work
          have h₂ := ht.work
          have h₃ := allot_sum e hn h
          have h₄ := congrArg (leafWork f) e
          rw [leafWork_append] at h₄
          dsimp only
          omega
        · have h₁ := congrArg (leafPeak f) e
          rw [leafPeak_append,← hl.peak,← ht.peak] at h₁
          exact h₁

end Rank2.Online
