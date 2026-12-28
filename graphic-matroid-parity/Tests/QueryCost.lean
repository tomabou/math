import GMP.Queries.Keys.Sweep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Every bit of a comparison key has a charge

Even the disabled and unsuccessful tags traverse every coordinate.
The formulas below hold for arbitrary state contents, including a
traversal that has already reached the null node.
-/

namespace GMP.Queries.TagChecks

open Keys GMP.Cost GMP.Structures

variable {X Y : Type}

theorem digits (h u w x i : ℕ) (s : Trie.Storage) :
    (loopFrom Trie.tick h u (((false,w),x),i,s)).2 = 16*h + 1 := by
  induction h generalizing u x i with
  | zero => rfl
  | succ h ih =>
    rw [loopFrom]
    simp only [Trie.tick,Cost.bind,Cost.mod,Cost.div,frame,Trie.jump_eq,
      Bool.false_eq_true,false_and,ite_false,ih]
    omega

theorem key (k : Keys.Format) (h : ℕ) (x : k.Data) (p : Trie.Position) :
    (k.find (((false,h),x),p)).2 + 1 = (16*h+2)*k.width := by
  induction k generalizing p with
  | atom =>
    change ℕ at x
    change (loopFrom Trie.tick h 0 (((false,h),x),p.1,p.2)).2+1 = (16*h+2)*1
    rw [digits]
    omega
  | pair k l left right =>
    have a := left x.1 p
    have b := right x.2 (k.find (((false,h),x.1),p)).1
    simp only [Format.find,Format.childPair,Cost.bind,frame,Format.width,mul_add]
    omega

theorem inspect (k : Keys.Format) (q : Buckets.Query k) :
    (Buckets.inspect k q).2 = (16*q.1.1.2.1+2)*k.width + 8 := by
  have a := key k q.1.1.2.1 q.1.2 (q.1.1.2.2+1,q.2.1)
  simp only [Buckets.inspect,Buckets.fetch,Cost.bind,frame,Cost.read,Cost.add,Cost.lt,Cost.ret]
  omega

theorem at_tag (T : Test X Y) (M N h i : ℕ) (y : Y) (s : Buckets.Data) :
    (Index.atTag T (((N,M,h,i),y),s)).2 =
      (T.point ((h,i),y)).2 + (16*h+2)*T.kind.width + 14 := by
  simp only [Index.atTag,Cost.bind,frame,Index.unpack,Cost.conj,Cost.div,Cost.ret,inspect]
  omega

theorem scan (T : Test X Y) (q : ℕ × ℕ × ℕ) (i : ℕ) (y : Y)
    (a : Bool × ℕ) (s : Buckets.Data) :
    let z := Index.scan T i (((q,y),a),s)
    z.1.1.1 = (q,y) ∧
      z.2 = (T.point ((q.2.2,i),y)).2 + (16*q.2.2+2)*T.kind.width + 16 := by
  obtain ⟨N,M,h⟩ := q
  simp only [Index.scan,Cost.bind,frame,Index.collect,Cost.branch,Cost.ret,at_tag]
  split <;> exact ⟨rfl,rfl⟩

theorem pass (T : Test X Y) (q : ℕ × ℕ × ℕ) (n : ℕ) (y : Y)
    (a : Bool × ℕ) (s : Buckets.Data) :
    let z := loop n (Index.scan T) (((q,y),a),s)
    z.1.1.1 = (q,y) ∧
      z.2 = 1 + n*((16*q.2.2+2)*T.kind.width+18) +
        ∑ i ∈ Finset.range n, (T.point ((q.2.2,i),y)).2 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_mul,add_zero]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    let z := loop n (Index.scan T) (((q,y),a),s)
    have e : z.1 = (((q,y),z.1.1.2),z.1.2) := by rw [← ih.1]
    have t := scan T q n y z.1.1.2 z.1.2
    rw [← e] at t
    rw [loop_succ,Finset.sum_range_succ,Nat.succ_mul]
    refine ⟨t.1,?_⟩
    have b := t.2
    have c := ih.2
    dsimp only [z] at b ⊢
    omega

/-- The cost for any state consists of an exit test, a full traversal
plus fixed work at each tag, and the costs of the point formulas. -/
theorem query (T : Test X Y) (s : Index.State) (y : Y) :
    let N := s.1
    let h := s.2.1.2
    (Index.query T (s,y)).2 = 1 + N*((16*h+2)*T.kind.width+18) +
      ∑ i ∈ Finset.range N, (T.point ((h,i),y)).2 :=
  (pass T (s.1,s.2.1) s.1 y (false,0) s.2.2).2

end GMP.Queries.TagChecks
